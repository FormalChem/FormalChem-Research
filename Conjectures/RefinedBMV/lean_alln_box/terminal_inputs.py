"""Keep the terminal rectangle's individual kernel reductions within the build memory limit."""
import json
import re

from bundle_tile_rows import separate_numeric_fields
from emit_tile_stages import SRC, module_text, write_text_if_changed
from flat_row_data import literal_owners


def group_sources(factor, rows, bit_fields):
    tile = "BoxTile199To279"
    main = tile + "Certified" + factor + str(rows.start) + "Numbers"
    sources = {}
    aliases = []
    owners = literal_owners(tile)

    def write(name, imports, body):
        sources[name] = module_text(dict.fromkeys(owners.get(i, i) for i in imports), body)

    for k in rows:
        row = tile + "Source" + factor + "Row" + str(k)
        group = main if len(rows) == 1 else tile + "Column" + factor + "Row" + str(k) + "Numbers"
        components = [tile + side + factor + "Row" + str(k) + "Data" for side in ("Local", "Upper")]
        separate_numeric_fields(group, [*components, row + "Numbers"], write)
        name = row + "Numbers_signed"
        signed = group + "Signed"
        goal = sources[signed].split("theorem " + name + " : ", 1)[1].split(" := by\n", 1)[0]
        mass, word = (part.strip() for part in goal.split(" ∧\n"))
        opts = ["set_option maxRecDepth 50000", "set_option maxHeartbeats 0", ""]
        receipts = []
        for suffix, statement in [("SignedMassBound", mass), ("SignedWord", word)]:
            origin = group + suffix
            receipts.append(origin)
            imports = [group + "Inputs"]
            proof = []
            if bit_fields and suffix == "SignedWord":
                imports.append("BoxRawBitFields")
                proof.append("  simp only [box_raw_bit_rounded]")
            write(origin, imports, [*opts, f"theorem {row}{suffix} : {statement} := by",
                                    *proof, "  decide +kernel"])
        write(signed, receipts, [f"theorem {name} : {goal} :=",
                                 f"  ⟨{row}SignedMassBound, {row}SignedWord⟩"])
        if bit_fields:
            for suffix, lemma in [("Norms", "box_raw_bit_norm"), ("Major", "box_raw_bit_rounded")]:
                part = group + suffix
                source = sources[part]
                if source.count("  decide +kernel\n") != 1:
                    raise ValueError(part)
                sources[part] = ("import BoxRawBitFields\n" + source.replace(
                    "  decide +kernel\n", "  simp only [" + lemma + "]\n  decide +kernel\n"))
        aliases.append(group)
    if len(aliases) > 1:
        write(main, aliases, [])
    return main, sources


def configure(factor, rows, bit_fields=True):
    main, sources = group_sources(factor, rows, bit_fields)
    target = SRC / (main + ".lean")
    current = target.read_text() if target.is_file() else ""
    if "Numbers_signed :" in current:
        # Verify that all existing public statement headers and literal definitions survive the split.
        def declarations(text):
            return {m[1]: " ".join(m[2].split()) for m in re.finditer(
                r"^theorem (\w+)\s+((?:(?!^\w)[\s\S])*?)\s*:=", text, re.M)}
        headers = declarations(current)
        merged = {}
        for text in sources.values():
            merged.update(declarations(text))
        if not headers or any(merged.get(n) != h for n, h in headers.items()):
            raise ValueError("public theorem statement mismatch in " + main)
        literals = set(re.findall(r"^ +boxRowLiteral [^\n]*", current, re.M))
        staged = {line for text in sources.values() for line in text.splitlines()
                  if line.lstrip().startswith("boxRowLiteral ")}
        if not literals.issubset(staged):
            raise ValueError("input literal mismatch in " + main)
    obj = SRC / ".olean_box"
    for n, source in sources.items():
        file = SRC / (n + ".lean")
        if (obj / (n + ".olean")).is_file() and (not file.is_file() or file.read_text() != source):
            raise ValueError("would change a compiled module: " + n)
    for n, source in sources.items():
        if n != main:
            write_text_if_changed(SRC / (n + ".lean"), source)
    write_text_if_changed(target, sources[main])
    return main


def layouts():
    path = SRC / ".olean_box" / "terminal-input-layouts.json"
    return json.loads(path.read_text()) if path.is_file() else {}
