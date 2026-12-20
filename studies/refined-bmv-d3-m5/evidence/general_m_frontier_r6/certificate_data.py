"""Read an R6 certificate, from the consolidated result or a fresh search output."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent

def read(name):
    master=HERE/'FINDINGS_R6.json'
    if master.is_file():
        return json.loads(master.read_text())['exact_payloads'][name]
    return json.loads((HERE/name).read_text())
