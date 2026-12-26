module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Shape

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def lin0 (B : Box) : Row := (plus (times ((-B.a0)*(-B.a0)) unit0) (plus (times (den*(-B.a0)) unit1) (plus (times ((-B.a0)*den) unit1) (times (den*den) unit7))))
theorem lin0_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin0 B) :=
  (productRow (at0 X) (at1 X) (at1 X) (at7 X) (lo h.h0) (lo h.h0))

def lin1 (B : Box) : Row := (plus (times (B.b0*B.b0) unit0) (plus (times ((-den)*B.b0) unit1) (plus (times (B.b0*(-den)) unit1) (times ((-den)*(-den)) unit7))))
theorem lin1_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin1 B) :=
  (productRow (at0 X) (at1 X) (at1 X) (at7 X) (hi h.h0) (hi h.h0))

def lin2 (B : Box) : Row := (plus (times (B.b0*(-B.a0)) unit0) (plus (times ((-den)*(-B.a0)) unit1) (plus (times (B.b0*den) unit1) (times ((-den)*den) unit7))))
theorem lin2_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin2 B) :=
  (productRow (at0 X) (at1 X) (at1 X) (at7 X) (hi h.h0) (lo h.h0))

def lin3 (B : Box) : Row := (plus (times ((-B.a0)*B.b0) unit0) (plus (times (den*B.b0) unit1) (plus (times ((-B.a0)*(-den)) unit1) (times (den*(-den)) unit7))))
theorem lin3_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin3 B) :=
  (productRow (at0 X) (at1 X) (at1 X) (at7 X) (lo h.h0) (hi h.h0))

def lin4 (B : Box) : Row := (plus (times ((-B.a0)*(-B.a1)) unit0) (plus (times (den*(-B.a1)) unit1) (plus (times ((-B.a0)*den) unit2) (times (den*den) unit8))))
theorem lin4_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin4 B) :=
  (productRow (at0 X) (at1 X) (at2 X) (at8 X) (lo h.h0) (lo h.h1))

def lin5 (B : Box) : Row := (plus (times (B.b0*B.b1) unit0) (plus (times ((-den)*B.b1) unit1) (plus (times (B.b0*(-den)) unit2) (times ((-den)*(-den)) unit8))))
theorem lin5_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin5 B) :=
  (productRow (at0 X) (at1 X) (at2 X) (at8 X) (hi h.h0) (hi h.h1))

def lin6 (B : Box) : Row := (plus (times (B.b0*(-B.a1)) unit0) (plus (times ((-den)*(-B.a1)) unit1) (plus (times (B.b0*den) unit2) (times ((-den)*den) unit8))))
theorem lin6_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin6 B) :=
  (productRow (at0 X) (at1 X) (at2 X) (at8 X) (hi h.h0) (lo h.h1))

def lin7 (B : Box) : Row := (plus (times ((-B.a0)*B.b1) unit0) (plus (times (den*B.b1) unit1) (plus (times ((-B.a0)*(-den)) unit2) (times (den*(-den)) unit8))))
theorem lin7_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin7 B) :=
  (productRow (at0 X) (at1 X) (at2 X) (at8 X) (lo h.h0) (hi h.h1))

def lin8 (B : Box) : Row := (plus (times ((-B.a0)*(-B.a2)) unit0) (plus (times (den*(-B.a2)) unit1) (plus (times ((-B.a0)*den) unit3) (times (den*den) unit9))))
theorem lin8_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin8 B) :=
  (productRow (at0 X) (at1 X) (at3 X) (at9 X) (lo h.h0) (lo h.h2))

def lin9 (B : Box) : Row := (plus (times (B.b0*B.b2) unit0) (plus (times ((-den)*B.b2) unit1) (plus (times (B.b0*(-den)) unit3) (times ((-den)*(-den)) unit9))))
theorem lin9_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin9 B) :=
  (productRow (at0 X) (at1 X) (at3 X) (at9 X) (hi h.h0) (hi h.h2))

def lin10 (B : Box) : Row := (plus (times (B.b0*(-B.a2)) unit0) (plus (times ((-den)*(-B.a2)) unit1) (plus (times (B.b0*den) unit3) (times ((-den)*den) unit9))))
theorem lin10_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin10 B) :=
  (productRow (at0 X) (at1 X) (at3 X) (at9 X) (hi h.h0) (lo h.h2))

def lin11 (B : Box) : Row := (plus (times ((-B.a0)*B.b2) unit0) (plus (times (den*B.b2) unit1) (plus (times ((-B.a0)*(-den)) unit3) (times (den*(-den)) unit9))))
theorem lin11_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin11 B) :=
  (productRow (at0 X) (at1 X) (at3 X) (at9 X) (lo h.h0) (hi h.h2))

def lin12 (B : Box) : Row := (plus (times ((-B.a0)*(-B.a3)) unit0) (plus (times (den*(-B.a3)) unit1) (plus (times ((-B.a0)*den) unit4) (times (den*den) unit10))))
theorem lin12_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin12 B) :=
  (productRow (at0 X) (at1 X) (at4 X) (at10 X) (lo h.h0) (lo h.h3))

def lin13 (B : Box) : Row := (plus (times (B.b0*B.b3) unit0) (plus (times ((-den)*B.b3) unit1) (plus (times (B.b0*(-den)) unit4) (times ((-den)*(-den)) unit10))))
theorem lin13_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin13 B) :=
  (productRow (at0 X) (at1 X) (at4 X) (at10 X) (hi h.h0) (hi h.h3))

def lin14 (B : Box) : Row := (plus (times (B.b0*(-B.a3)) unit0) (plus (times ((-den)*(-B.a3)) unit1) (plus (times (B.b0*den) unit4) (times ((-den)*den) unit10))))
theorem lin14_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin14 B) :=
  (productRow (at0 X) (at1 X) (at4 X) (at10 X) (hi h.h0) (lo h.h3))

def lin15 (B : Box) : Row := (plus (times ((-B.a0)*B.b3) unit0) (plus (times (den*B.b3) unit1) (plus (times ((-B.a0)*(-den)) unit4) (times (den*(-den)) unit10))))
theorem lin15_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin15 B) :=
  (productRow (at0 X) (at1 X) (at4 X) (at10 X) (lo h.h0) (hi h.h3))

def lin16 (B : Box) : Row := (plus (times ((-B.a0)*(-B.a4)) unit0) (plus (times (den*(-B.a4)) unit1) (plus (times ((-B.a0)*den) unit5) (times (den*den) unit11))))
theorem lin16_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin16 B) :=
  (productRow (at0 X) (at1 X) (at5 X) (at11 X) (lo h.h0) (lo h.h4))

def lin17 (B : Box) : Row := (plus (times (B.b0*B.b4) unit0) (plus (times ((-den)*B.b4) unit1) (plus (times (B.b0*(-den)) unit5) (times ((-den)*(-den)) unit11))))
theorem lin17_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin17 B) :=
  (productRow (at0 X) (at1 X) (at5 X) (at11 X) (hi h.h0) (hi h.h4))

def lin18 (B : Box) : Row := (plus (times (B.b0*(-B.a4)) unit0) (plus (times ((-den)*(-B.a4)) unit1) (plus (times (B.b0*den) unit5) (times ((-den)*den) unit11))))
theorem lin18_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin18 B) :=
  (productRow (at0 X) (at1 X) (at5 X) (at11 X) (hi h.h0) (lo h.h4))

def lin19 (B : Box) : Row := (plus (times ((-B.a0)*B.b4) unit0) (plus (times (den*B.b4) unit1) (plus (times ((-B.a0)*(-den)) unit5) (times (den*(-den)) unit11))))
theorem lin19_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin19 B) :=
  (productRow (at0 X) (at1 X) (at5 X) (at11 X) (lo h.h0) (hi h.h4))

def lin20 (B : Box) : Row := (plus (times ((-B.a0)*(-B.a5)) unit0) (plus (times (den*(-B.a5)) unit1) (plus (times ((-B.a0)*den) unit6) (times (den*den) unit12))))
theorem lin20_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin20 B) :=
  (productRow (at0 X) (at1 X) (at6 X) (at12 X) (lo h.h0) (lo h.h5))

def lin21 (B : Box) : Row := (plus (times (B.b0*B.b5) unit0) (plus (times ((-den)*B.b5) unit1) (plus (times (B.b0*(-den)) unit6) (times ((-den)*(-den)) unit12))))
theorem lin21_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin21 B) :=
  (productRow (at0 X) (at1 X) (at6 X) (at12 X) (hi h.h0) (hi h.h5))

def lin22 (B : Box) : Row := (plus (times (B.b0*(-B.a5)) unit0) (plus (times ((-den)*(-B.a5)) unit1) (plus (times (B.b0*den) unit6) (times ((-den)*den) unit12))))
theorem lin22_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin22 B) :=
  (productRow (at0 X) (at1 X) (at6 X) (at12 X) (hi h.h0) (lo h.h5))

def lin23 (B : Box) : Row := (plus (times ((-B.a0)*B.b5) unit0) (plus (times (den*B.b5) unit1) (plus (times ((-B.a0)*(-den)) unit6) (times (den*(-den)) unit12))))
theorem lin23_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin23 B) :=
  (productRow (at0 X) (at1 X) (at6 X) (at12 X) (lo h.h0) (hi h.h5))

def lin24 (B : Box) : Row := (plus (times ((-B.a1)*(-B.a1)) unit0) (plus (times (den*(-B.a1)) unit2) (plus (times ((-B.a1)*den) unit2) (times (den*den) unit13))))
theorem lin24_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin24 B) :=
  (productRow (at0 X) (at2 X) (at2 X) (at13 X) (lo h.h1) (lo h.h1))

def lin25 (B : Box) : Row := (plus (times (B.b1*B.b1) unit0) (plus (times ((-den)*B.b1) unit2) (plus (times (B.b1*(-den)) unit2) (times ((-den)*(-den)) unit13))))
theorem lin25_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin25 B) :=
  (productRow (at0 X) (at2 X) (at2 X) (at13 X) (hi h.h1) (hi h.h1))

def lin26 (B : Box) : Row := (plus (times (B.b1*(-B.a1)) unit0) (plus (times ((-den)*(-B.a1)) unit2) (plus (times (B.b1*den) unit2) (times ((-den)*den) unit13))))
theorem lin26_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin26 B) :=
  (productRow (at0 X) (at2 X) (at2 X) (at13 X) (hi h.h1) (lo h.h1))

def lin27 (B : Box) : Row := (plus (times ((-B.a1)*B.b1) unit0) (plus (times (den*B.b1) unit2) (plus (times ((-B.a1)*(-den)) unit2) (times (den*(-den)) unit13))))
theorem lin27_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin27 B) :=
  (productRow (at0 X) (at2 X) (at2 X) (at13 X) (lo h.h1) (hi h.h1))

def lin28 (B : Box) : Row := (plus (times ((-B.a1)*(-B.a2)) unit0) (plus (times (den*(-B.a2)) unit2) (plus (times ((-B.a1)*den) unit3) (times (den*den) unit14))))
theorem lin28_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin28 B) :=
  (productRow (at0 X) (at2 X) (at3 X) (at14 X) (lo h.h1) (lo h.h2))

def lin29 (B : Box) : Row := (plus (times (B.b1*B.b2) unit0) (plus (times ((-den)*B.b2) unit2) (plus (times (B.b1*(-den)) unit3) (times ((-den)*(-den)) unit14))))
theorem lin29_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin29 B) :=
  (productRow (at0 X) (at2 X) (at3 X) (at14 X) (hi h.h1) (hi h.h2))

def lin30 (B : Box) : Row := (plus (times (B.b1*(-B.a2)) unit0) (plus (times ((-den)*(-B.a2)) unit2) (plus (times (B.b1*den) unit3) (times ((-den)*den) unit14))))
theorem lin30_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin30 B) :=
  (productRow (at0 X) (at2 X) (at3 X) (at14 X) (hi h.h1) (lo h.h2))

def lin31 (B : Box) : Row := (plus (times ((-B.a1)*B.b2) unit0) (plus (times (den*B.b2) unit2) (plus (times ((-B.a1)*(-den)) unit3) (times (den*(-den)) unit14))))
theorem lin31_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin31 B) :=
  (productRow (at0 X) (at2 X) (at3 X) (at14 X) (lo h.h1) (hi h.h2))

def lin32 (B : Box) : Row := (plus (times ((-B.a1)*(-B.a3)) unit0) (plus (times (den*(-B.a3)) unit2) (plus (times ((-B.a1)*den) unit4) (times (den*den) unit15))))
theorem lin32_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin32 B) :=
  (productRow (at0 X) (at2 X) (at4 X) (at15 X) (lo h.h1) (lo h.h3))

def lin33 (B : Box) : Row := (plus (times (B.b1*B.b3) unit0) (plus (times ((-den)*B.b3) unit2) (plus (times (B.b1*(-den)) unit4) (times ((-den)*(-den)) unit15))))
theorem lin33_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin33 B) :=
  (productRow (at0 X) (at2 X) (at4 X) (at15 X) (hi h.h1) (hi h.h3))

def lin34 (B : Box) : Row := (plus (times (B.b1*(-B.a3)) unit0) (plus (times ((-den)*(-B.a3)) unit2) (plus (times (B.b1*den) unit4) (times ((-den)*den) unit15))))
theorem lin34_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin34 B) :=
  (productRow (at0 X) (at2 X) (at4 X) (at15 X) (hi h.h1) (lo h.h3))

def lin35 (B : Box) : Row := (plus (times ((-B.a1)*B.b3) unit0) (plus (times (den*B.b3) unit2) (plus (times ((-B.a1)*(-den)) unit4) (times (den*(-den)) unit15))))
theorem lin35_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin35 B) :=
  (productRow (at0 X) (at2 X) (at4 X) (at15 X) (lo h.h1) (hi h.h3))

def lin36 (B : Box) : Row := (plus (times ((-B.a1)*(-B.a4)) unit0) (plus (times (den*(-B.a4)) unit2) (plus (times ((-B.a1)*den) unit5) (times (den*den) unit16))))
theorem lin36_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin36 B) :=
  (productRow (at0 X) (at2 X) (at5 X) (at16 X) (lo h.h1) (lo h.h4))

def lin37 (B : Box) : Row := (plus (times (B.b1*B.b4) unit0) (plus (times ((-den)*B.b4) unit2) (plus (times (B.b1*(-den)) unit5) (times ((-den)*(-den)) unit16))))
theorem lin37_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin37 B) :=
  (productRow (at0 X) (at2 X) (at5 X) (at16 X) (hi h.h1) (hi h.h4))

def lin38 (B : Box) : Row := (plus (times (B.b1*(-B.a4)) unit0) (plus (times ((-den)*(-B.a4)) unit2) (plus (times (B.b1*den) unit5) (times ((-den)*den) unit16))))
theorem lin38_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin38 B) :=
  (productRow (at0 X) (at2 X) (at5 X) (at16 X) (hi h.h1) (lo h.h4))

def lin39 (B : Box) : Row := (plus (times ((-B.a1)*B.b4) unit0) (plus (times (den*B.b4) unit2) (plus (times ((-B.a1)*(-den)) unit5) (times (den*(-den)) unit16))))
theorem lin39_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin39 B) :=
  (productRow (at0 X) (at2 X) (at5 X) (at16 X) (lo h.h1) (hi h.h4))

def lin40 (B : Box) : Row := (plus (times ((-B.a1)*(-B.a5)) unit0) (plus (times (den*(-B.a5)) unit2) (plus (times ((-B.a1)*den) unit6) (times (den*den) unit17))))
theorem lin40_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin40 B) :=
  (productRow (at0 X) (at2 X) (at6 X) (at17 X) (lo h.h1) (lo h.h5))

def lin41 (B : Box) : Row := (plus (times (B.b1*B.b5) unit0) (plus (times ((-den)*B.b5) unit2) (plus (times (B.b1*(-den)) unit6) (times ((-den)*(-den)) unit17))))
theorem lin41_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin41 B) :=
  (productRow (at0 X) (at2 X) (at6 X) (at17 X) (hi h.h1) (hi h.h5))

def lin42 (B : Box) : Row := (plus (times (B.b1*(-B.a5)) unit0) (plus (times ((-den)*(-B.a5)) unit2) (plus (times (B.b1*den) unit6) (times ((-den)*den) unit17))))
theorem lin42_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin42 B) :=
  (productRow (at0 X) (at2 X) (at6 X) (at17 X) (hi h.h1) (lo h.h5))

def lin43 (B : Box) : Row := (plus (times ((-B.a1)*B.b5) unit0) (plus (times (den*B.b5) unit2) (plus (times ((-B.a1)*(-den)) unit6) (times (den*(-den)) unit17))))
theorem lin43_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin43 B) :=
  (productRow (at0 X) (at2 X) (at6 X) (at17 X) (lo h.h1) (hi h.h5))

def lin44 (B : Box) : Row := (plus (times ((-B.a2)*(-B.a2)) unit0) (plus (times (den*(-B.a2)) unit3) (plus (times ((-B.a2)*den) unit3) (times (den*den) unit18))))
theorem lin44_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin44 B) :=
  (productRow (at0 X) (at3 X) (at3 X) (at18 X) (lo h.h2) (lo h.h2))

def lin45 (B : Box) : Row := (plus (times (B.b2*B.b2) unit0) (plus (times ((-den)*B.b2) unit3) (plus (times (B.b2*(-den)) unit3) (times ((-den)*(-den)) unit18))))
theorem lin45_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin45 B) :=
  (productRow (at0 X) (at3 X) (at3 X) (at18 X) (hi h.h2) (hi h.h2))

def lin46 (B : Box) : Row := (plus (times (B.b2*(-B.a2)) unit0) (plus (times ((-den)*(-B.a2)) unit3) (plus (times (B.b2*den) unit3) (times ((-den)*den) unit18))))
theorem lin46_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin46 B) :=
  (productRow (at0 X) (at3 X) (at3 X) (at18 X) (hi h.h2) (lo h.h2))

def lin47 (B : Box) : Row := (plus (times ((-B.a2)*B.b2) unit0) (plus (times (den*B.b2) unit3) (plus (times ((-B.a2)*(-den)) unit3) (times (den*(-den)) unit18))))
theorem lin47_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin47 B) :=
  (productRow (at0 X) (at3 X) (at3 X) (at18 X) (lo h.h2) (hi h.h2))

def lin48 (B : Box) : Row := (plus (times ((-B.a2)*(-B.a3)) unit0) (plus (times (den*(-B.a3)) unit3) (plus (times ((-B.a2)*den) unit4) (times (den*den) unit19))))
theorem lin48_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin48 B) :=
  (productRow (at0 X) (at3 X) (at4 X) (at19 X) (lo h.h2) (lo h.h3))

def lin49 (B : Box) : Row := (plus (times (B.b2*B.b3) unit0) (plus (times ((-den)*B.b3) unit3) (plus (times (B.b2*(-den)) unit4) (times ((-den)*(-den)) unit19))))
theorem lin49_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin49 B) :=
  (productRow (at0 X) (at3 X) (at4 X) (at19 X) (hi h.h2) (hi h.h3))

def lin50 (B : Box) : Row := (plus (times (B.b2*(-B.a3)) unit0) (plus (times ((-den)*(-B.a3)) unit3) (plus (times (B.b2*den) unit4) (times ((-den)*den) unit19))))
theorem lin50_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin50 B) :=
  (productRow (at0 X) (at3 X) (at4 X) (at19 X) (hi h.h2) (lo h.h3))

def lin51 (B : Box) : Row := (plus (times ((-B.a2)*B.b3) unit0) (plus (times (den*B.b3) unit3) (plus (times ((-B.a2)*(-den)) unit4) (times (den*(-den)) unit19))))
theorem lin51_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin51 B) :=
  (productRow (at0 X) (at3 X) (at4 X) (at19 X) (lo h.h2) (hi h.h3))

def lin52 (B : Box) : Row := (plus (times ((-B.a2)*(-B.a4)) unit0) (plus (times (den*(-B.a4)) unit3) (plus (times ((-B.a2)*den) unit5) (times (den*den) unit20))))
theorem lin52_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin52 B) :=
  (productRow (at0 X) (at3 X) (at5 X) (at20 X) (lo h.h2) (lo h.h4))

def lin53 (B : Box) : Row := (plus (times (B.b2*B.b4) unit0) (plus (times ((-den)*B.b4) unit3) (plus (times (B.b2*(-den)) unit5) (times ((-den)*(-den)) unit20))))
theorem lin53_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin53 B) :=
  (productRow (at0 X) (at3 X) (at5 X) (at20 X) (hi h.h2) (hi h.h4))

def lin54 (B : Box) : Row := (plus (times (B.b2*(-B.a4)) unit0) (plus (times ((-den)*(-B.a4)) unit3) (plus (times (B.b2*den) unit5) (times ((-den)*den) unit20))))
theorem lin54_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin54 B) :=
  (productRow (at0 X) (at3 X) (at5 X) (at20 X) (hi h.h2) (lo h.h4))

def lin55 (B : Box) : Row := (plus (times ((-B.a2)*B.b4) unit0) (plus (times (den*B.b4) unit3) (plus (times ((-B.a2)*(-den)) unit5) (times (den*(-den)) unit20))))
theorem lin55_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin55 B) :=
  (productRow (at0 X) (at3 X) (at5 X) (at20 X) (lo h.h2) (hi h.h4))

def lin56 (B : Box) : Row := (plus (times ((-B.a2)*(-B.a5)) unit0) (plus (times (den*(-B.a5)) unit3) (plus (times ((-B.a2)*den) unit6) (times (den*den) unit21))))
theorem lin56_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin56 B) :=
  (productRow (at0 X) (at3 X) (at6 X) (at21 X) (lo h.h2) (lo h.h5))

def lin57 (B : Box) : Row := (plus (times (B.b2*B.b5) unit0) (plus (times ((-den)*B.b5) unit3) (plus (times (B.b2*(-den)) unit6) (times ((-den)*(-den)) unit21))))
theorem lin57_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin57 B) :=
  (productRow (at0 X) (at3 X) (at6 X) (at21 X) (hi h.h2) (hi h.h5))

def lin58 (B : Box) : Row := (plus (times (B.b2*(-B.a5)) unit0) (plus (times ((-den)*(-B.a5)) unit3) (plus (times (B.b2*den) unit6) (times ((-den)*den) unit21))))
theorem lin58_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin58 B) :=
  (productRow (at0 X) (at3 X) (at6 X) (at21 X) (hi h.h2) (lo h.h5))

def lin59 (B : Box) : Row := (plus (times ((-B.a2)*B.b5) unit0) (plus (times (den*B.b5) unit3) (plus (times ((-B.a2)*(-den)) unit6) (times (den*(-den)) unit21))))
theorem lin59_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin59 B) :=
  (productRow (at0 X) (at3 X) (at6 X) (at21 X) (lo h.h2) (hi h.h5))

def lin60 (B : Box) : Row := (plus (times ((-B.a3)*(-B.a3)) unit0) (plus (times (den*(-B.a3)) unit4) (plus (times ((-B.a3)*den) unit4) (times (den*den) unit22))))
theorem lin60_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin60 B) :=
  (productRow (at0 X) (at4 X) (at4 X) (at22 X) (lo h.h3) (lo h.h3))

def lin61 (B : Box) : Row := (plus (times (B.b3*B.b3) unit0) (plus (times ((-den)*B.b3) unit4) (plus (times (B.b3*(-den)) unit4) (times ((-den)*(-den)) unit22))))
theorem lin61_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin61 B) :=
  (productRow (at0 X) (at4 X) (at4 X) (at22 X) (hi h.h3) (hi h.h3))

def lin62 (B : Box) : Row := (plus (times (B.b3*(-B.a3)) unit0) (plus (times ((-den)*(-B.a3)) unit4) (plus (times (B.b3*den) unit4) (times ((-den)*den) unit22))))
theorem lin62_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin62 B) :=
  (productRow (at0 X) (at4 X) (at4 X) (at22 X) (hi h.h3) (lo h.h3))

def lin63 (B : Box) : Row := (plus (times ((-B.a3)*B.b3) unit0) (plus (times (den*B.b3) unit4) (plus (times ((-B.a3)*(-den)) unit4) (times (den*(-den)) unit22))))
theorem lin63_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin63 B) :=
  (productRow (at0 X) (at4 X) (at4 X) (at22 X) (lo h.h3) (hi h.h3))

def lin64 (B : Box) : Row := (plus (times ((-B.a3)*(-B.a4)) unit0) (plus (times (den*(-B.a4)) unit4) (plus (times ((-B.a3)*den) unit5) (times (den*den) unit23))))
theorem lin64_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin64 B) :=
  (productRow (at0 X) (at4 X) (at5 X) (at23 X) (lo h.h3) (lo h.h4))

def lin65 (B : Box) : Row := (plus (times (B.b3*B.b4) unit0) (plus (times ((-den)*B.b4) unit4) (plus (times (B.b3*(-den)) unit5) (times ((-den)*(-den)) unit23))))
theorem lin65_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin65 B) :=
  (productRow (at0 X) (at4 X) (at5 X) (at23 X) (hi h.h3) (hi h.h4))

def lin66 (B : Box) : Row := (plus (times (B.b3*(-B.a4)) unit0) (plus (times ((-den)*(-B.a4)) unit4) (plus (times (B.b3*den) unit5) (times ((-den)*den) unit23))))
theorem lin66_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin66 B) :=
  (productRow (at0 X) (at4 X) (at5 X) (at23 X) (hi h.h3) (lo h.h4))

def lin67 (B : Box) : Row := (plus (times ((-B.a3)*B.b4) unit0) (plus (times (den*B.b4) unit4) (plus (times ((-B.a3)*(-den)) unit5) (times (den*(-den)) unit23))))
theorem lin67_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin67 B) :=
  (productRow (at0 X) (at4 X) (at5 X) (at23 X) (lo h.h3) (hi h.h4))

def lin68 (B : Box) : Row := (plus (times ((-B.a3)*(-B.a5)) unit0) (plus (times (den*(-B.a5)) unit4) (plus (times ((-B.a3)*den) unit6) (times (den*den) unit24))))
theorem lin68_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin68 B) :=
  (productRow (at0 X) (at4 X) (at6 X) (at24 X) (lo h.h3) (lo h.h5))

def lin69 (B : Box) : Row := (plus (times (B.b3*B.b5) unit0) (plus (times ((-den)*B.b5) unit4) (plus (times (B.b3*(-den)) unit6) (times ((-den)*(-den)) unit24))))
theorem lin69_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin69 B) :=
  (productRow (at0 X) (at4 X) (at6 X) (at24 X) (hi h.h3) (hi h.h5))

def lin70 (B : Box) : Row := (plus (times (B.b3*(-B.a5)) unit0) (plus (times ((-den)*(-B.a5)) unit4) (plus (times (B.b3*den) unit6) (times ((-den)*den) unit24))))
theorem lin70_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin70 B) :=
  (productRow (at0 X) (at4 X) (at6 X) (at24 X) (hi h.h3) (lo h.h5))

def lin71 (B : Box) : Row := (plus (times ((-B.a3)*B.b5) unit0) (plus (times (den*B.b5) unit4) (plus (times ((-B.a3)*(-den)) unit6) (times (den*(-den)) unit24))))
theorem lin71_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin71 B) :=
  (productRow (at0 X) (at4 X) (at6 X) (at24 X) (lo h.h3) (hi h.h5))

def lin72 (B : Box) : Row := (plus (times ((-B.a4)*(-B.a4)) unit0) (plus (times (den*(-B.a4)) unit5) (plus (times ((-B.a4)*den) unit5) (times (den*den) unit25))))
theorem lin72_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin72 B) :=
  (productRow (at0 X) (at5 X) (at5 X) (at25 X) (lo h.h4) (lo h.h4))

def lin73 (B : Box) : Row := (plus (times (B.b4*B.b4) unit0) (plus (times ((-den)*B.b4) unit5) (plus (times (B.b4*(-den)) unit5) (times ((-den)*(-den)) unit25))))
theorem lin73_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin73 B) :=
  (productRow (at0 X) (at5 X) (at5 X) (at25 X) (hi h.h4) (hi h.h4))

def lin74 (B : Box) : Row := (plus (times (B.b4*(-B.a4)) unit0) (plus (times ((-den)*(-B.a4)) unit5) (plus (times (B.b4*den) unit5) (times ((-den)*den) unit25))))
theorem lin74_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin74 B) :=
  (productRow (at0 X) (at5 X) (at5 X) (at25 X) (hi h.h4) (lo h.h4))

def lin75 (B : Box) : Row := (plus (times ((-B.a4)*B.b4) unit0) (plus (times (den*B.b4) unit5) (plus (times ((-B.a4)*(-den)) unit5) (times (den*(-den)) unit25))))
theorem lin75_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin75 B) :=
  (productRow (at0 X) (at5 X) (at5 X) (at25 X) (lo h.h4) (hi h.h4))

def lin76 (B : Box) : Row := (plus (times ((-B.a4)*(-B.a5)) unit0) (plus (times (den*(-B.a5)) unit5) (plus (times ((-B.a4)*den) unit6) (times (den*den) unit26))))
theorem lin76_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin76 B) :=
  (productRow (at0 X) (at5 X) (at6 X) (at26 X) (lo h.h4) (lo h.h5))

def lin77 (B : Box) : Row := (plus (times (B.b4*B.b5) unit0) (plus (times ((-den)*B.b5) unit5) (plus (times (B.b4*(-den)) unit6) (times ((-den)*(-den)) unit26))))
theorem lin77_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin77 B) :=
  (productRow (at0 X) (at5 X) (at6 X) (at26 X) (hi h.h4) (hi h.h5))

def lin78 (B : Box) : Row := (plus (times (B.b4*(-B.a5)) unit0) (plus (times ((-den)*(-B.a5)) unit5) (plus (times (B.b4*den) unit6) (times ((-den)*den) unit26))))
theorem lin78_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin78 B) :=
  (productRow (at0 X) (at5 X) (at6 X) (at26 X) (hi h.h4) (lo h.h5))

def lin79 (B : Box) : Row := (plus (times ((-B.a4)*B.b5) unit0) (plus (times (den*B.b5) unit5) (plus (times ((-B.a4)*(-den)) unit6) (times (den*(-den)) unit26))))
theorem lin79_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin79 B) :=
  (productRow (at0 X) (at5 X) (at6 X) (at26 X) (lo h.h4) (hi h.h5))

def lin80 (B : Box) : Row := (plus (times ((-B.a5)*(-B.a5)) unit0) (plus (times (den*(-B.a5)) unit6) (plus (times ((-B.a5)*den) unit6) (times (den*den) unit27))))
theorem lin80_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin80 B) :=
  (productRow (at0 X) (at6 X) (at6 X) (at27 X) (lo h.h5) (lo h.h5))

def lin81 (B : Box) : Row := (plus (times (B.b5*B.b5) unit0) (plus (times ((-den)*B.b5) unit6) (plus (times (B.b5*(-den)) unit6) (times ((-den)*(-den)) unit27))))
theorem lin81_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin81 B) :=
  (productRow (at0 X) (at6 X) (at6 X) (at27 X) (hi h.h5) (hi h.h5))

def lin82 (B : Box) : Row := (plus (times (B.b5*(-B.a5)) unit0) (plus (times ((-den)*(-B.a5)) unit6) (plus (times (B.b5*den) unit6) (times ((-den)*den) unit27))))
theorem lin82_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin82 B) :=
  (productRow (at0 X) (at6 X) (at6 X) (at27 X) (hi h.h5) (lo h.h5))

def lin83 (B : Box) : Row := (plus (times ((-B.a5)*B.b5) unit0) (plus (times (den*B.b5) unit6) (plus (times ((-B.a5)*(-den)) unit6) (times (den*(-den)) unit27))))
theorem lin83_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin83 B) :=
  (productRow (at0 X) (at6 X) (at6 X) (at27 X) (lo h.h5) (hi h.h5))

def lin84 (_B : Box) : Row := (plus unit1 (times (-1) unit2))
theorem lin84_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin84 B) :=
  (basicOrder (at1 X) (at2 X) h.o01)

def lin85 (B : Box) : Row := (plus (times (-B.a0) unit1) (plus (times (-(-B.a0)) unit2) (plus (times den unit7) (times (-den) unit8))))
theorem lin85_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin85 B) :=
  (orderRow (at1 X) (at2 X) (at7 X) (rev8 X) h.o01 (lo h.h0))

def lin86 (B : Box) : Row := (plus (times B.b0 unit1) (plus (times (-B.b0) unit2) (plus (times (-den) unit7) (times (-(-den)) unit8))))
theorem lin86_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin86 B) :=
  (orderRow (at1 X) (at2 X) (at7 X) (rev8 X) h.o01 (hi h.h0))

def lin87 (B : Box) : Row := (plus (times (-B.a1) unit1) (plus (times (-(-B.a1)) unit2) (plus (times den unit8) (times (-den) unit13))))
theorem lin87_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin87 B) :=
  (orderRow (at1 X) (at2 X) (at8 X) (at13 X) h.o01 (lo h.h1))

def lin88 (B : Box) : Row := (plus (times B.b1 unit1) (plus (times (-B.b1) unit2) (plus (times (-den) unit8) (times (-(-den)) unit13))))
theorem lin88_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin88 B) :=
  (orderRow (at1 X) (at2 X) (at8 X) (at13 X) h.o01 (hi h.h1))

def lin89 (B : Box) : Row := (plus (times (-B.a2) unit1) (plus (times (-(-B.a2)) unit2) (plus (times den unit9) (times (-den) unit14))))
theorem lin89_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin89 B) :=
  (orderRow (at1 X) (at2 X) (at9 X) (at14 X) h.o01 (lo h.h2))

def lin90 (B : Box) : Row := (plus (times B.b2 unit1) (plus (times (-B.b2) unit2) (plus (times (-den) unit9) (times (-(-den)) unit14))))
theorem lin90_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin90 B) :=
  (orderRow (at1 X) (at2 X) (at9 X) (at14 X) h.o01 (hi h.h2))

def lin91 (B : Box) : Row := (plus (times (-B.a3) unit1) (plus (times (-(-B.a3)) unit2) (plus (times den unit10) (times (-den) unit15))))
theorem lin91_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin91 B) :=
  (orderRow (at1 X) (at2 X) (at10 X) (at15 X) h.o01 (lo h.h3))

def lin92 (B : Box) : Row := (plus (times B.b3 unit1) (plus (times (-B.b3) unit2) (plus (times (-den) unit10) (times (-(-den)) unit15))))
theorem lin92_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin92 B) :=
  (orderRow (at1 X) (at2 X) (at10 X) (at15 X) h.o01 (hi h.h3))

def lin93 (B : Box) : Row := (plus (times (-B.a4) unit1) (plus (times (-(-B.a4)) unit2) (plus (times den unit11) (times (-den) unit16))))
theorem lin93_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin93 B) :=
  (orderRow (at1 X) (at2 X) (at11 X) (at16 X) h.o01 (lo h.h4))

def lin94 (B : Box) : Row := (plus (times B.b4 unit1) (plus (times (-B.b4) unit2) (plus (times (-den) unit11) (times (-(-den)) unit16))))
theorem lin94_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin94 B) :=
  (orderRow (at1 X) (at2 X) (at11 X) (at16 X) h.o01 (hi h.h4))

def lin95 (B : Box) : Row := (plus (times (-B.a5) unit1) (plus (times (-(-B.a5)) unit2) (plus (times den unit12) (times (-den) unit17))))
theorem lin95_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin95 B) :=
  (orderRow (at1 X) (at2 X) (at12 X) (at17 X) h.o01 (lo h.h5))

def lin96 (B : Box) : Row := (plus (times B.b5 unit1) (plus (times (-B.b5) unit2) (plus (times (-den) unit12) (times (-(-den)) unit17))))
theorem lin96_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin96 B) :=
  (orderRow (at1 X) (at2 X) (at12 X) (at17 X) h.o01 (hi h.h5))

def lin97 (_B : Box) : Row := (plus unit1 (times (-1) unit3))
theorem lin97_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin97 B) :=
  (basicOrder (at1 X) (at3 X) h.o02)

def lin98 (B : Box) : Row := (plus (times (-B.a0) unit1) (plus (times (-(-B.a0)) unit3) (plus (times den unit7) (times (-den) unit9))))
theorem lin98_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin98 B) :=
  (orderRow (at1 X) (at3 X) (at7 X) (rev9 X) h.o02 (lo h.h0))

def lin99 (B : Box) : Row := (plus (times B.b0 unit1) (plus (times (-B.b0) unit3) (plus (times (-den) unit7) (times (-(-den)) unit9))))
theorem lin99_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin99 B) :=
  (orderRow (at1 X) (at3 X) (at7 X) (rev9 X) h.o02 (hi h.h0))

def lin100 (B : Box) : Row := (plus (times (-B.a1) unit1) (plus (times (-(-B.a1)) unit3) (plus (times den unit8) (times (-den) unit14))))
theorem lin100_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin100 B) :=
  (orderRow (at1 X) (at3 X) (at8 X) (rev14 X) h.o02 (lo h.h1))

def lin101 (B : Box) : Row := (plus (times B.b1 unit1) (plus (times (-B.b1) unit3) (plus (times (-den) unit8) (times (-(-den)) unit14))))
theorem lin101_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin101 B) :=
  (orderRow (at1 X) (at3 X) (at8 X) (rev14 X) h.o02 (hi h.h1))

def lin102 (B : Box) : Row := (plus (times (-B.a2) unit1) (plus (times (-(-B.a2)) unit3) (plus (times den unit9) (times (-den) unit18))))
theorem lin102_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin102 B) :=
  (orderRow (at1 X) (at3 X) (at9 X) (at18 X) h.o02 (lo h.h2))

def lin103 (B : Box) : Row := (plus (times B.b2 unit1) (plus (times (-B.b2) unit3) (plus (times (-den) unit9) (times (-(-den)) unit18))))
theorem lin103_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin103 B) :=
  (orderRow (at1 X) (at3 X) (at9 X) (at18 X) h.o02 (hi h.h2))

def lin104 (B : Box) : Row := (plus (times (-B.a3) unit1) (plus (times (-(-B.a3)) unit3) (plus (times den unit10) (times (-den) unit19))))
theorem lin104_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin104 B) :=
  (orderRow (at1 X) (at3 X) (at10 X) (at19 X) h.o02 (lo h.h3))

def lin105 (B : Box) : Row := (plus (times B.b3 unit1) (plus (times (-B.b3) unit3) (plus (times (-den) unit10) (times (-(-den)) unit19))))
theorem lin105_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin105 B) :=
  (orderRow (at1 X) (at3 X) (at10 X) (at19 X) h.o02 (hi h.h3))

def lin106 (B : Box) : Row := (plus (times (-B.a4) unit1) (plus (times (-(-B.a4)) unit3) (plus (times den unit11) (times (-den) unit20))))
theorem lin106_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin106 B) :=
  (orderRow (at1 X) (at3 X) (at11 X) (at20 X) h.o02 (lo h.h4))

def lin107 (B : Box) : Row := (plus (times B.b4 unit1) (plus (times (-B.b4) unit3) (plus (times (-den) unit11) (times (-(-den)) unit20))))
theorem lin107_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin107 B) :=
  (orderRow (at1 X) (at3 X) (at11 X) (at20 X) h.o02 (hi h.h4))

def lin108 (B : Box) : Row := (plus (times (-B.a5) unit1) (plus (times (-(-B.a5)) unit3) (plus (times den unit12) (times (-den) unit21))))
theorem lin108_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin108 B) :=
  (orderRow (at1 X) (at3 X) (at12 X) (at21 X) h.o02 (lo h.h5))

def lin109 (B : Box) : Row := (plus (times B.b5 unit1) (plus (times (-B.b5) unit3) (plus (times (-den) unit12) (times (-(-den)) unit21))))
theorem lin109_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin109 B) :=
  (orderRow (at1 X) (at3 X) (at12 X) (at21 X) h.o02 (hi h.h5))

def lin110 (_B : Box) : Row := (plus unit1 (times (-1) unit4))
theorem lin110_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin110 B) :=
  (basicOrder (at1 X) (at4 X) h.o03)

def lin111 (B : Box) : Row := (plus (times (-B.a0) unit1) (plus (times (-(-B.a0)) unit4) (plus (times den unit7) (times (-den) unit10))))
theorem lin111_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin111 B) :=
  (orderRow (at1 X) (at4 X) (at7 X) (rev10 X) h.o03 (lo h.h0))

def lin112 (B : Box) : Row := (plus (times B.b0 unit1) (plus (times (-B.b0) unit4) (plus (times (-den) unit7) (times (-(-den)) unit10))))
theorem lin112_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin112 B) :=
  (orderRow (at1 X) (at4 X) (at7 X) (rev10 X) h.o03 (hi h.h0))

def lin113 (B : Box) : Row := (plus (times (-B.a1) unit1) (plus (times (-(-B.a1)) unit4) (plus (times den unit8) (times (-den) unit15))))
theorem lin113_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin113 B) :=
  (orderRow (at1 X) (at4 X) (at8 X) (rev15 X) h.o03 (lo h.h1))

def lin114 (B : Box) : Row := (plus (times B.b1 unit1) (plus (times (-B.b1) unit4) (plus (times (-den) unit8) (times (-(-den)) unit15))))
theorem lin114_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin114 B) :=
  (orderRow (at1 X) (at4 X) (at8 X) (rev15 X) h.o03 (hi h.h1))

def lin115 (B : Box) : Row := (plus (times (-B.a2) unit1) (plus (times (-(-B.a2)) unit4) (plus (times den unit9) (times (-den) unit19))))
theorem lin115_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin115 B) :=
  (orderRow (at1 X) (at4 X) (at9 X) (rev19 X) h.o03 (lo h.h2))

def lin116 (B : Box) : Row := (plus (times B.b2 unit1) (plus (times (-B.b2) unit4) (plus (times (-den) unit9) (times (-(-den)) unit19))))
theorem lin116_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin116 B) :=
  (orderRow (at1 X) (at4 X) (at9 X) (rev19 X) h.o03 (hi h.h2))

def lin117 (B : Box) : Row := (plus (times (-B.a3) unit1) (plus (times (-(-B.a3)) unit4) (plus (times den unit10) (times (-den) unit22))))
theorem lin117_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin117 B) :=
  (orderRow (at1 X) (at4 X) (at10 X) (at22 X) h.o03 (lo h.h3))

def lin118 (B : Box) : Row := (plus (times B.b3 unit1) (plus (times (-B.b3) unit4) (plus (times (-den) unit10) (times (-(-den)) unit22))))
theorem lin118_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin118 B) :=
  (orderRow (at1 X) (at4 X) (at10 X) (at22 X) h.o03 (hi h.h3))

def lin119 (B : Box) : Row := (plus (times (-B.a4) unit1) (plus (times (-(-B.a4)) unit4) (plus (times den unit11) (times (-den) unit23))))
theorem lin119_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin119 B) :=
  (orderRow (at1 X) (at4 X) (at11 X) (at23 X) h.o03 (lo h.h4))

def lin120 (B : Box) : Row := (plus (times B.b4 unit1) (plus (times (-B.b4) unit4) (plus (times (-den) unit11) (times (-(-den)) unit23))))
theorem lin120_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin120 B) :=
  (orderRow (at1 X) (at4 X) (at11 X) (at23 X) h.o03 (hi h.h4))

def lin121 (B : Box) : Row := (plus (times (-B.a5) unit1) (plus (times (-(-B.a5)) unit4) (plus (times den unit12) (times (-den) unit24))))
theorem lin121_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin121 B) :=
  (orderRow (at1 X) (at4 X) (at12 X) (at24 X) h.o03 (lo h.h5))

def lin122 (B : Box) : Row := (plus (times B.b5 unit1) (plus (times (-B.b5) unit4) (plus (times (-den) unit12) (times (-(-den)) unit24))))
theorem lin122_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin122 B) :=
  (orderRow (at1 X) (at4 X) (at12 X) (at24 X) h.o03 (hi h.h5))

def lin123 (_B : Box) : Row := (plus unit1 (times (-1) unit5))
theorem lin123_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin123 B) :=
  (basicOrder (at1 X) (at5 X) h.o04)

def lin124 (B : Box) : Row := (plus (times (-B.a0) unit1) (plus (times (-(-B.a0)) unit5) (plus (times den unit7) (times (-den) unit11))))
theorem lin124_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin124 B) :=
  (orderRow (at1 X) (at5 X) (at7 X) (rev11 X) h.o04 (lo h.h0))

def lin125 (B : Box) : Row := (plus (times B.b0 unit1) (plus (times (-B.b0) unit5) (plus (times (-den) unit7) (times (-(-den)) unit11))))
theorem lin125_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin125 B) :=
  (orderRow (at1 X) (at5 X) (at7 X) (rev11 X) h.o04 (hi h.h0))

def lin126 (B : Box) : Row := (plus (times (-B.a1) unit1) (plus (times (-(-B.a1)) unit5) (plus (times den unit8) (times (-den) unit16))))
theorem lin126_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin126 B) :=
  (orderRow (at1 X) (at5 X) (at8 X) (rev16 X) h.o04 (lo h.h1))

def lin127 (B : Box) : Row := (plus (times B.b1 unit1) (plus (times (-B.b1) unit5) (plus (times (-den) unit8) (times (-(-den)) unit16))))
theorem lin127_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin127 B) :=
  (orderRow (at1 X) (at5 X) (at8 X) (rev16 X) h.o04 (hi h.h1))

def lin128 (B : Box) : Row := (plus (times (-B.a2) unit1) (plus (times (-(-B.a2)) unit5) (plus (times den unit9) (times (-den) unit20))))
theorem lin128_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin128 B) :=
  (orderRow (at1 X) (at5 X) (at9 X) (rev20 X) h.o04 (lo h.h2))

def lin129 (B : Box) : Row := (plus (times B.b2 unit1) (plus (times (-B.b2) unit5) (plus (times (-den) unit9) (times (-(-den)) unit20))))
theorem lin129_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin129 B) :=
  (orderRow (at1 X) (at5 X) (at9 X) (rev20 X) h.o04 (hi h.h2))

def lin130 (B : Box) : Row := (plus (times (-B.a3) unit1) (plus (times (-(-B.a3)) unit5) (plus (times den unit10) (times (-den) unit23))))
theorem lin130_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin130 B) :=
  (orderRow (at1 X) (at5 X) (at10 X) (rev23 X) h.o04 (lo h.h3))

def lin131 (B : Box) : Row := (plus (times B.b3 unit1) (plus (times (-B.b3) unit5) (plus (times (-den) unit10) (times (-(-den)) unit23))))
theorem lin131_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin131 B) :=
  (orderRow (at1 X) (at5 X) (at10 X) (rev23 X) h.o04 (hi h.h3))

def lin132 (B : Box) : Row := (plus (times (-B.a4) unit1) (plus (times (-(-B.a4)) unit5) (plus (times den unit11) (times (-den) unit25))))
theorem lin132_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin132 B) :=
  (orderRow (at1 X) (at5 X) (at11 X) (at25 X) h.o04 (lo h.h4))

def lin133 (B : Box) : Row := (plus (times B.b4 unit1) (plus (times (-B.b4) unit5) (plus (times (-den) unit11) (times (-(-den)) unit25))))
theorem lin133_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin133 B) :=
  (orderRow (at1 X) (at5 X) (at11 X) (at25 X) h.o04 (hi h.h4))

def lin134 (B : Box) : Row := (plus (times (-B.a5) unit1) (plus (times (-(-B.a5)) unit5) (plus (times den unit12) (times (-den) unit26))))
theorem lin134_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin134 B) :=
  (orderRow (at1 X) (at5 X) (at12 X) (at26 X) h.o04 (lo h.h5))

def lin135 (B : Box) : Row := (plus (times B.b5 unit1) (plus (times (-B.b5) unit5) (plus (times (-den) unit12) (times (-(-den)) unit26))))
theorem lin135_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin135 B) :=
  (orderRow (at1 X) (at5 X) (at12 X) (at26 X) h.o04 (hi h.h5))

def lin136 (_B : Box) : Row := (plus unit1 (times (-1) unit6))
theorem lin136_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin136 B) :=
  (basicOrder (at1 X) (at6 X) h.o05)

def lin137 (B : Box) : Row := (plus (times (-B.a0) unit1) (plus (times (-(-B.a0)) unit6) (plus (times den unit7) (times (-den) unit12))))
theorem lin137_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin137 B) :=
  (orderRow (at1 X) (at6 X) (at7 X) (rev12 X) h.o05 (lo h.h0))

def lin138 (B : Box) : Row := (plus (times B.b0 unit1) (plus (times (-B.b0) unit6) (plus (times (-den) unit7) (times (-(-den)) unit12))))
theorem lin138_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin138 B) :=
  (orderRow (at1 X) (at6 X) (at7 X) (rev12 X) h.o05 (hi h.h0))

def lin139 (B : Box) : Row := (plus (times (-B.a1) unit1) (plus (times (-(-B.a1)) unit6) (plus (times den unit8) (times (-den) unit17))))
theorem lin139_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin139 B) :=
  (orderRow (at1 X) (at6 X) (at8 X) (rev17 X) h.o05 (lo h.h1))

def lin140 (B : Box) : Row := (plus (times B.b1 unit1) (plus (times (-B.b1) unit6) (plus (times (-den) unit8) (times (-(-den)) unit17))))
theorem lin140_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin140 B) :=
  (orderRow (at1 X) (at6 X) (at8 X) (rev17 X) h.o05 (hi h.h1))

def lin141 (B : Box) : Row := (plus (times (-B.a2) unit1) (plus (times (-(-B.a2)) unit6) (plus (times den unit9) (times (-den) unit21))))
theorem lin141_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin141 B) :=
  (orderRow (at1 X) (at6 X) (at9 X) (rev21 X) h.o05 (lo h.h2))

def lin142 (B : Box) : Row := (plus (times B.b2 unit1) (plus (times (-B.b2) unit6) (plus (times (-den) unit9) (times (-(-den)) unit21))))
theorem lin142_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin142 B) :=
  (orderRow (at1 X) (at6 X) (at9 X) (rev21 X) h.o05 (hi h.h2))

def lin143 (B : Box) : Row := (plus (times (-B.a3) unit1) (plus (times (-(-B.a3)) unit6) (plus (times den unit10) (times (-den) unit24))))
theorem lin143_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin143 B) :=
  (orderRow (at1 X) (at6 X) (at10 X) (rev24 X) h.o05 (lo h.h3))

def lin144 (B : Box) : Row := (plus (times B.b3 unit1) (plus (times (-B.b3) unit6) (plus (times (-den) unit10) (times (-(-den)) unit24))))
theorem lin144_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin144 B) :=
  (orderRow (at1 X) (at6 X) (at10 X) (rev24 X) h.o05 (hi h.h3))

def lin145 (B : Box) : Row := (plus (times (-B.a4) unit1) (plus (times (-(-B.a4)) unit6) (plus (times den unit11) (times (-den) unit26))))
theorem lin145_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin145 B) :=
  (orderRow (at1 X) (at6 X) (at11 X) (rev26 X) h.o05 (lo h.h4))

def lin146 (B : Box) : Row := (plus (times B.b4 unit1) (plus (times (-B.b4) unit6) (plus (times (-den) unit11) (times (-(-den)) unit26))))
theorem lin146_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin146 B) :=
  (orderRow (at1 X) (at6 X) (at11 X) (rev26 X) h.o05 (hi h.h4))

def lin147 (B : Box) : Row := (plus (times (-B.a5) unit1) (plus (times (-(-B.a5)) unit6) (plus (times den unit12) (times (-den) unit27))))
theorem lin147_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin147 B) :=
  (orderRow (at1 X) (at6 X) (at12 X) (at27 X) h.o05 (lo h.h5))

def lin148 (B : Box) : Row := (plus (times B.b5 unit1) (plus (times (-B.b5) unit6) (plus (times (-den) unit12) (times (-(-den)) unit27))))
theorem lin148_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin148 B) :=
  (orderRow (at1 X) (at6 X) (at12 X) (at27 X) h.o05 (hi h.h5))

def lin149 (_B : Box) : Row := (plus unit2 (times (-1) unit3))
theorem lin149_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin149 B) :=
  (basicOrder (at2 X) (at3 X) h.o12)

def lin150 (B : Box) : Row := (plus (times (-B.a0) unit2) (plus (times (-(-B.a0)) unit3) (plus (times den unit8) (times (-den) unit9))))
theorem lin150_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin150 B) :=
  (orderRow (at2 X) (at3 X) (rev8 X) (rev9 X) h.o12 (lo h.h0))

def lin151 (B : Box) : Row := (plus (times B.b0 unit2) (plus (times (-B.b0) unit3) (plus (times (-den) unit8) (times (-(-den)) unit9))))
theorem lin151_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin151 B) :=
  (orderRow (at2 X) (at3 X) (rev8 X) (rev9 X) h.o12 (hi h.h0))

def lin152 (B : Box) : Row := (plus (times (-B.a1) unit2) (plus (times (-(-B.a1)) unit3) (plus (times den unit13) (times (-den) unit14))))
theorem lin152_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin152 B) :=
  (orderRow (at2 X) (at3 X) (at13 X) (rev14 X) h.o12 (lo h.h1))

def lin153 (B : Box) : Row := (plus (times B.b1 unit2) (plus (times (-B.b1) unit3) (plus (times (-den) unit13) (times (-(-den)) unit14))))
theorem lin153_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin153 B) :=
  (orderRow (at2 X) (at3 X) (at13 X) (rev14 X) h.o12 (hi h.h1))

def lin154 (B : Box) : Row := (plus (times (-B.a2) unit2) (plus (times (-(-B.a2)) unit3) (plus (times den unit14) (times (-den) unit18))))
theorem lin154_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin154 B) :=
  (orderRow (at2 X) (at3 X) (at14 X) (at18 X) h.o12 (lo h.h2))

def lin155 (B : Box) : Row := (plus (times B.b2 unit2) (plus (times (-B.b2) unit3) (plus (times (-den) unit14) (times (-(-den)) unit18))))
theorem lin155_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin155 B) :=
  (orderRow (at2 X) (at3 X) (at14 X) (at18 X) h.o12 (hi h.h2))

def lin156 (B : Box) : Row := (plus (times (-B.a3) unit2) (plus (times (-(-B.a3)) unit3) (plus (times den unit15) (times (-den) unit19))))
theorem lin156_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin156 B) :=
  (orderRow (at2 X) (at3 X) (at15 X) (at19 X) h.o12 (lo h.h3))

def lin157 (B : Box) : Row := (plus (times B.b3 unit2) (plus (times (-B.b3) unit3) (plus (times (-den) unit15) (times (-(-den)) unit19))))
theorem lin157_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin157 B) :=
  (orderRow (at2 X) (at3 X) (at15 X) (at19 X) h.o12 (hi h.h3))

def lin158 (B : Box) : Row := (plus (times (-B.a4) unit2) (plus (times (-(-B.a4)) unit3) (plus (times den unit16) (times (-den) unit20))))
theorem lin158_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin158 B) :=
  (orderRow (at2 X) (at3 X) (at16 X) (at20 X) h.o12 (lo h.h4))

def lin159 (B : Box) : Row := (plus (times B.b4 unit2) (plus (times (-B.b4) unit3) (plus (times (-den) unit16) (times (-(-den)) unit20))))
theorem lin159_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin159 B) :=
  (orderRow (at2 X) (at3 X) (at16 X) (at20 X) h.o12 (hi h.h4))

def lin160 (B : Box) : Row := (plus (times (-B.a5) unit2) (plus (times (-(-B.a5)) unit3) (plus (times den unit17) (times (-den) unit21))))
theorem lin160_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin160 B) :=
  (orderRow (at2 X) (at3 X) (at17 X) (at21 X) h.o12 (lo h.h5))

def lin161 (B : Box) : Row := (plus (times B.b5 unit2) (plus (times (-B.b5) unit3) (plus (times (-den) unit17) (times (-(-den)) unit21))))
theorem lin161_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin161 B) :=
  (orderRow (at2 X) (at3 X) (at17 X) (at21 X) h.o12 (hi h.h5))

def lin162 (_B : Box) : Row := (plus unit2 (times (-1) unit4))
theorem lin162_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin162 B) :=
  (basicOrder (at2 X) (at4 X) h.o13)

def lin163 (B : Box) : Row := (plus (times (-B.a0) unit2) (plus (times (-(-B.a0)) unit4) (plus (times den unit8) (times (-den) unit10))))
theorem lin163_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin163 B) :=
  (orderRow (at2 X) (at4 X) (rev8 X) (rev10 X) h.o13 (lo h.h0))

def lin164 (B : Box) : Row := (plus (times B.b0 unit2) (plus (times (-B.b0) unit4) (plus (times (-den) unit8) (times (-(-den)) unit10))))
theorem lin164_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin164 B) :=
  (orderRow (at2 X) (at4 X) (rev8 X) (rev10 X) h.o13 (hi h.h0))

def lin165 (B : Box) : Row := (plus (times (-B.a1) unit2) (plus (times (-(-B.a1)) unit4) (plus (times den unit13) (times (-den) unit15))))
theorem lin165_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin165 B) :=
  (orderRow (at2 X) (at4 X) (at13 X) (rev15 X) h.o13 (lo h.h1))

def lin166 (B : Box) : Row := (plus (times B.b1 unit2) (plus (times (-B.b1) unit4) (plus (times (-den) unit13) (times (-(-den)) unit15))))
theorem lin166_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin166 B) :=
  (orderRow (at2 X) (at4 X) (at13 X) (rev15 X) h.o13 (hi h.h1))

def lin167 (B : Box) : Row := (plus (times (-B.a2) unit2) (plus (times (-(-B.a2)) unit4) (plus (times den unit14) (times (-den) unit19))))
theorem lin167_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin167 B) :=
  (orderRow (at2 X) (at4 X) (at14 X) (rev19 X) h.o13 (lo h.h2))

def lin168 (B : Box) : Row := (plus (times B.b2 unit2) (plus (times (-B.b2) unit4) (plus (times (-den) unit14) (times (-(-den)) unit19))))
theorem lin168_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin168 B) :=
  (orderRow (at2 X) (at4 X) (at14 X) (rev19 X) h.o13 (hi h.h2))

def lin169 (B : Box) : Row := (plus (times (-B.a3) unit2) (plus (times (-(-B.a3)) unit4) (plus (times den unit15) (times (-den) unit22))))
theorem lin169_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin169 B) :=
  (orderRow (at2 X) (at4 X) (at15 X) (at22 X) h.o13 (lo h.h3))

def lin170 (B : Box) : Row := (plus (times B.b3 unit2) (plus (times (-B.b3) unit4) (plus (times (-den) unit15) (times (-(-den)) unit22))))
theorem lin170_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin170 B) :=
  (orderRow (at2 X) (at4 X) (at15 X) (at22 X) h.o13 (hi h.h3))

def lin171 (B : Box) : Row := (plus (times (-B.a4) unit2) (plus (times (-(-B.a4)) unit4) (plus (times den unit16) (times (-den) unit23))))
theorem lin171_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin171 B) :=
  (orderRow (at2 X) (at4 X) (at16 X) (at23 X) h.o13 (lo h.h4))

def lin172 (B : Box) : Row := (plus (times B.b4 unit2) (plus (times (-B.b4) unit4) (plus (times (-den) unit16) (times (-(-den)) unit23))))
theorem lin172_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin172 B) :=
  (orderRow (at2 X) (at4 X) (at16 X) (at23 X) h.o13 (hi h.h4))

def lin173 (B : Box) : Row := (plus (times (-B.a5) unit2) (plus (times (-(-B.a5)) unit4) (plus (times den unit17) (times (-den) unit24))))
theorem lin173_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin173 B) :=
  (orderRow (at2 X) (at4 X) (at17 X) (at24 X) h.o13 (lo h.h5))

def lin174 (B : Box) : Row := (plus (times B.b5 unit2) (plus (times (-B.b5) unit4) (plus (times (-den) unit17) (times (-(-den)) unit24))))
theorem lin174_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin174 B) :=
  (orderRow (at2 X) (at4 X) (at17 X) (at24 X) h.o13 (hi h.h5))

def lin175 (_B : Box) : Row := (plus unit2 (times (-1) unit5))
theorem lin175_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin175 B) :=
  (basicOrder (at2 X) (at5 X) h.o14)

def lin176 (B : Box) : Row := (plus (times (-B.a0) unit2) (plus (times (-(-B.a0)) unit5) (plus (times den unit8) (times (-den) unit11))))
theorem lin176_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin176 B) :=
  (orderRow (at2 X) (at5 X) (rev8 X) (rev11 X) h.o14 (lo h.h0))

def lin177 (B : Box) : Row := (plus (times B.b0 unit2) (plus (times (-B.b0) unit5) (plus (times (-den) unit8) (times (-(-den)) unit11))))
theorem lin177_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin177 B) :=
  (orderRow (at2 X) (at5 X) (rev8 X) (rev11 X) h.o14 (hi h.h0))

def lin178 (B : Box) : Row := (plus (times (-B.a1) unit2) (plus (times (-(-B.a1)) unit5) (plus (times den unit13) (times (-den) unit16))))
theorem lin178_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin178 B) :=
  (orderRow (at2 X) (at5 X) (at13 X) (rev16 X) h.o14 (lo h.h1))

def lin179 (B : Box) : Row := (plus (times B.b1 unit2) (plus (times (-B.b1) unit5) (plus (times (-den) unit13) (times (-(-den)) unit16))))
theorem lin179_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin179 B) :=
  (orderRow (at2 X) (at5 X) (at13 X) (rev16 X) h.o14 (hi h.h1))

def lin180 (B : Box) : Row := (plus (times (-B.a2) unit2) (plus (times (-(-B.a2)) unit5) (plus (times den unit14) (times (-den) unit20))))
theorem lin180_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin180 B) :=
  (orderRow (at2 X) (at5 X) (at14 X) (rev20 X) h.o14 (lo h.h2))

def lin181 (B : Box) : Row := (plus (times B.b2 unit2) (plus (times (-B.b2) unit5) (plus (times (-den) unit14) (times (-(-den)) unit20))))
theorem lin181_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin181 B) :=
  (orderRow (at2 X) (at5 X) (at14 X) (rev20 X) h.o14 (hi h.h2))

def lin182 (B : Box) : Row := (plus (times (-B.a3) unit2) (plus (times (-(-B.a3)) unit5) (plus (times den unit15) (times (-den) unit23))))
theorem lin182_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin182 B) :=
  (orderRow (at2 X) (at5 X) (at15 X) (rev23 X) h.o14 (lo h.h3))

def lin183 (B : Box) : Row := (plus (times B.b3 unit2) (plus (times (-B.b3) unit5) (plus (times (-den) unit15) (times (-(-den)) unit23))))
theorem lin183_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin183 B) :=
  (orderRow (at2 X) (at5 X) (at15 X) (rev23 X) h.o14 (hi h.h3))

def lin184 (B : Box) : Row := (plus (times (-B.a4) unit2) (plus (times (-(-B.a4)) unit5) (plus (times den unit16) (times (-den) unit25))))
theorem lin184_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin184 B) :=
  (orderRow (at2 X) (at5 X) (at16 X) (at25 X) h.o14 (lo h.h4))

def lin185 (B : Box) : Row := (plus (times B.b4 unit2) (plus (times (-B.b4) unit5) (plus (times (-den) unit16) (times (-(-den)) unit25))))
theorem lin185_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin185 B) :=
  (orderRow (at2 X) (at5 X) (at16 X) (at25 X) h.o14 (hi h.h4))

def lin186 (B : Box) : Row := (plus (times (-B.a5) unit2) (plus (times (-(-B.a5)) unit5) (plus (times den unit17) (times (-den) unit26))))
theorem lin186_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin186 B) :=
  (orderRow (at2 X) (at5 X) (at17 X) (at26 X) h.o14 (lo h.h5))

def lin187 (B : Box) : Row := (plus (times B.b5 unit2) (plus (times (-B.b5) unit5) (plus (times (-den) unit17) (times (-(-den)) unit26))))
theorem lin187_ok {X : Config 2 4} {B : Box} (h : State X B) : Valid (point X) (lin187 B) :=
  (orderRow (at2 X) (at5 X) (at17 X) (at26 X) h.o14 (hi h.h5))

end
end MorseAnd2DLJ.Pilot
