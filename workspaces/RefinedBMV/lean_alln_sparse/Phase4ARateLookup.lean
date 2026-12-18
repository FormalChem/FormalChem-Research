import Phase4ALowColumn0
import Phase4ALowColumn1
import Phase4ALowColumn2
import Phase4ALowColumn3
import Phase4ALowColumn4
import Phase4ALowColumn5
import Phase4ALowColumn6
import Phase4ALowColumn7
import Phase4ALowColumn8
import Phase4ALowColumn9
import Phase4ALowColumn10
import Phase4ALowColumn11
import Phase4ALowColumn12
import Phase4ALowColumn13
import Phase4ALowColumn14
import Phase4ALowColumn15
import Phase4ALowColumn16
import Phase4ARatePartition
namespace RefinedBMV.AllNCubic.Interior.LowOrders
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def arrays : Array (Array Cell) := #[col0.toArray,col1.toArray,col2.toArray,col3.toArray,col4.toArray,col5.toArray,col6.toArray,col7.toArray,col8.toArray,col9.toArray,col10.toArray,col11.toArray,col12.toArray,col13.toArray,col14.toArray,col15.toArray,col16.toArray,col17.toArray,col18.toArray,col19.toArray,col20.toArray,col21.toArray,col22.toArray,col23.toArray,col24.toArray,col25.toArray,col26.toArray,col27.toArray,col28.toArray,col29.toArray,col30.toArray,col31.toArray,col32.toArray,col33.toArray,col34.toArray,col35.toArray,col36.toArray,col37.toArray,col38.toArray,col39.toArray,col40.toArray,col41.toArray,col42.toArray,col43.toArray,col44.toArray,col45.toArray,col46.toArray,col47.toArray,col48.toArray,col49.toArray,col50.toArray,col51.toArray,col52.toArray,col53.toArray,col54.toArray,col55.toArray,col56.toArray,col57.toArray,col58.toArray,col59.toArray,col60.toArray,col61.toArray,col62.toArray,col63.toArray,col64.toArray,col65.toArray,col66.toArray,col67.toArray,col68.toArray,col69.toArray,col70.toArray,col71.toArray,col72.toArray,col73.toArray,col74.toArray,col75.toArray,col76.toArray,col77.toArray,col78.toArray,col79.toArray,col80.toArray,col81.toArray,col82.toArray,col83.toArray,col84.toArray]
def lookupCell (n : Nat) : Cell := (((arrays[n/256]?).getD #[])[n%256]?).getD default
end RefinedBMV.AllNCubic.Interior.LowOrders
