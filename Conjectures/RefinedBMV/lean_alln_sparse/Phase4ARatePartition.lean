import Phase4ALowOrders
namespace RefinedBMV.AllNCubic.Interior.LowOrders

structure Packet where
  ids : List Nat
  cells : List Cell

def Packet.Linked (p : Packet) (lookup : Nat → Cell) := p.ids.map lookup = p.cells

def legalRate (r : Rate) := decide (r.offset = -3*((r.offset.natAbs/3:Nat):Int))
def cellLegal (c : Cell) := legalRate c.beta && legalRate c.gap

structure Column where
  packet : Packet
  rate : Rate
  middle : Array Int

structure Column.Checked (col : Column) : Prop where
  digits : col.packet.cells.all Cell.valid = true
  small : (col.packet.cells.map Cell.mass).sum < 2^60
  rates : col.packet.cells.all (fun c => cellLegal c && c.gap==col.rate) = true
  low : (List.range 18).all (fun k => betaMoment col.packet.cells k == 0) = true
  middle : ∀ i : Fin 8, betaMoment col.packet.cells (18+i.val) = col.middle[i.val]?.getD 0

structure Row where
  packet : Packet
  rate : Rate

structure Row.Checked (row : Row) : Prop where
  digits : row.packet.cells.all Cell.valid = true
  small : (row.packet.cells.map Cell.mass).sum < 2^60
  rates : row.packet.cells.all (fun c => cellLegal c && c.beta==row.rate) = true
  low : (List.range 5).all (fun l => gapMoment row.packet.cells l == 0) = true

end RefinedBMV.AllNCubic.Interior.LowOrders
