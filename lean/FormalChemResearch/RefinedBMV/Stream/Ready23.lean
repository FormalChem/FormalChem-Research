module

public import FormalChemResearch.RefinedBMV.Stream.Table23_0
public import FormalChemResearch.RefinedBMV.Stream.Table23_1
public import FormalChemResearch.RefinedBMV.Stream.Table23_2
public import FormalChemResearch.RefinedBMV.Stream.Tables
public import FormalChemResearch.RefinedBMV.Tail.Support23
public import FormalChemResearch.RefinedBMV.Tail.Special23.Charges

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream.Table23
open Newton Sweep

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option Elab.async false

def data : Tables :=
  [(0,data0),(1,data1),(2,data2),(3,data3),(4,data4),(5,data5),(6,data6),(7,data7),(8,data8),(9,data9),(10,data10),(12,data12),(13,data13),(14,data14),(15,data15),(18,data18),(19,data19),(20,data20),(24,data24),(25,data25),(30,data30)]

theorem safe0 : safe data0 = true := by decide +kernel
theorem safe1 : safe data1 = true := by decide +kernel
theorem safe2 : safe data2 = true := by decide +kernel
theorem safe3 : safe data3 = true := by decide +kernel
theorem safe4 : safe data4 = true := by decide +kernel
theorem safe5 : safe data5 = true := by decide +kernel
theorem safe6 : safe data6 = true := by decide +kernel
theorem safe7 : safe data7 = true := by decide +kernel
theorem safe8 : safe data8 = true := by decide +kernel
theorem safe9 : safe data9 = true := by decide +kernel
theorem safe10 : safe data10 = true := by decide +kernel
theorem safe12 : safe data12 = true := by decide +kernel
theorem safe13 : safe data13 = true := by decide +kernel
theorem safe14 : safe data14 = true := by decide +kernel
theorem safe15 : safe data15 = true := by decide +kernel
theorem safe18 : safe data18 = true := by decide +kernel
theorem safe19 : safe data19 = true := by decide +kernel
theorem safe20 : safe data20 = true := by decide +kernel
theorem safe24 : safe data24 = true := by decide +kernel
theorem safe25 : safe data25 = true := by decide +kernel
theorem safe30 : safe data30 = true := by decide +kernel

theorem prepared : Prepared rates10 panel23Y panel23 data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,rfl,?_⟩
  exact
    Certified.cons same0 safe0 <|
    Certified.cons same1 safe1 <|
    Certified.cons same2 safe2 <|
    Certified.cons same3 safe3 <|
    Certified.cons same4 safe4 <|
    Certified.cons same5 safe5 <|
    Certified.cons same6 safe6 <|
    Certified.cons same7 safe7 <|
    Certified.cons same8 safe8 <|
    Certified.cons same9 safe9 <|
    Certified.cons same10 safe10 <|
    Certified.cons same12 safe12 <|
    Certified.cons same13 safe13 <|
    Certified.cons same14 safe14 <|
    Certified.cons same15 safe15 <|
    Certified.cons same18 safe18 <|
    Certified.cons same19 safe19 <|
    Certified.cons same20 safe20 <|
    Certified.cons same24 safe24 <|
    Certified.cons same25 safe25 <|
    Certified.cons same30 safe30 <|
    Certified.nil

end FormalChemResearch.RefinedBMV.Stream.Table23
