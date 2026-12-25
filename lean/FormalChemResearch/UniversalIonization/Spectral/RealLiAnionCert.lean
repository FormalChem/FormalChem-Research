module

public import Init

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Codes are n + 11 e with exponent (1+7e)/2. The 33-by-33 product
   grid has no carries between the two radial indices. A reversed kernel
   grid selects the middle coefficient of the product at digit 1088. -/
namespace AtomicIonization.Unconditional.RealLiAnionCert

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def D : Nat := 27574983749164790115835890395929084967088291840000000000000000000000000000000000000
def scale : Nat := 17899121613388611581458698177413497576048738523432175923788553219482368692329950270888857258323327493288755200000000000000000000000000000000000000000000000000000000000000000000000000
def bits : Nat := 1536
def base : Nat := 1 <<< bits
def bias : Nat := 1 <<< (bits-1)
def radix : Int := Int.ofNat base
def residue (x : Int) : Nat := (x % radix).toNat
def centered (x : Nat) := (x + bias) % base
def signed (x : Nat) : Int := Int.ofNat (centered x) - Int.ofNat bias
def center : Int := Int.ofNat (1 <<< (1088*bits))
def digit (p : Int) : Int :=
  ((p + center/2) / center + radix/2) % radix - radix/2

-- All arguments x are doubled exponents. Integration by parts on r > t.
def moment (x : Nat) : Nat → Nat
  | 0 => scale * 2 / x
  | n+1 => moment x n * (2*(n+1)) / x
def tri (x y j : Nat) : Nat → Nat
  | 0 => moment (x+y) j * 2 / x
  | i+1 => ((i+1) * tri x y j i + moment (x+y) (i+1+j)) * 2 / x
def exp2 (u : Nat) : Nat := 2 + 7*(u/11)
def halfK (l u v : Nat) : Nat :=
  tri (exp2 u) (exp2 v) (v%11+2+l) (u%11+1-l)
def rawK (l u v : Nat) := (halfK l u v + halfK l v u) * D
-- The table used by the contraction is in units of 1/D. The analytic
-- kernel uses 1/scale before the exact conversion to the table units.
-- Slots outside the triangular recurrence domain are unused and set to zero.
def supported (l u v : Nat) : Bool := l ≤ u%11+1 && l ≤ v%11+1
def kernel (l u v : Nat) : Nat :=
  if supported l u v then halfK l u v + halfK l v u else 0
def packedKernel (l u v : Nat) := kernel l u v * D / scale

-- Each bit mask specifies the supported columns of one density row.
def indices := List.range 33
def krow (l u mask : Nat) : Nat :=
  if mask == 0 then 0 else
  indices.foldl (fun acc v =>
    (acc <<< bits) + if (mask >>> v) % 2 == 0 then 0
                     else packedKernel l (min u v) (max u v)) 0
def table (l : Nat) (masks : List Nat) : Int :=
  Int.ofNat ((List.zipWith (krow l) indices masks).foldl
    (fun acc row => (acc <<< (33*bits)) + row) 0)

def validRow (l u mask : Nat) : Bool :=
  mask == 0 || indices.all fun v =>
    v < u || (mask >>> v) % 2 == 0 ||
    (supported l u v && packedKernel l u v * scale == rawK l u v && packedKernel l u v < (1 <<< 320))
def validTable (l : Nat) (masks : List Nat) : Bool :=
  (List.zipWith (validRow l) indices masks).all id

def masks0 : List Nat := [8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 0, 0, 0, 0, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 0, 0, 0, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655, 8586262655]
def K0 := table 0 masks0
def masks1 : List Nat := [0, 4287623230, 4287623230, 4287623230, 4287623230, 4287623230, 0, 0, 0, 0, 0, 0, 4287623230, 4287623230, 8582590526, 8582590526, 8582590526, 8582590526, 8582590526, 4287623230, 0, 0, 0, 4287623230, 4287623230, 8582590526, 8582590526, 8582590526, 8582590526, 8582590526, 8582590526, 8582590526, 8556888064]
def K1 := table 1 masks1
def masks2 : List Nat := [0, 0, 8573673500, 8573673500, 8573673500, 0, 0, 0, 0, 0, 0, 0, 0, 8574197788, 8574197788, 8574197788, 8574197788, 8574197788, 8574197788, 4279230464, 0, 0, 0, 0, 8574197788, 8574197788, 8574197788, 8574197788, 8574197788, 8574197788, 8574197788, 8574197788, 8573673500]
def K2 := table 2 masks2
def masks3 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8556888064, 8556888064, 8556888064, 8556888064, 8556888064, 0, 0, 0, 0, 0, 0, 8556888064, 8556888064, 8556888064, 8556888064, 8556888064, 8556888064, 8556888064, 8556888064]
def K3 := table 3 masks3
def masks4 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8522825728, 8522825728, 8522825728, 8522825728, 8522825728, 8522825728, 8522825728]
def K4 := table 4 masks4
def validKernels : Bool := validTable 0 masks0 && validTable 1 masks1 && validTable 2 masks2 && validTable 3 masks3 && validTable 4 masks4

abbrev Row := List Nat
abbrev Mat := List Row
abbrev Blocks := List Mat
def basis : List (List Nat) := [[0, 1, 2, 3, 11, 12, 13, 14, 15], [1, 2, 12, 13, 14, 15, 16], [13, 14, 15, 16]]
def encode (a : List (List (List Int))) := a.map fun m => m.map fun r => r.map residue
def X : Blocks := encode [[[-7110699, 3219989, -444193, 18644, 74021467, -138482803, 1277299265, -1659063048, 738801047], [3219989, -1457122, 201076, -8433, -32884334, 60799218, -570353328, 743613121, -332322918], [-444193, 201076, -27754, 1164, 4342079, -8301963, 77732697, -101795822, 45599999], [18644, -8433, 1164, -49, -184818, 336145, -3233989, 4242002, -1905491], [74021467, -32884334, 4342079, -184818, 7209164291, 12770498880, 4579785574, 6194432069, 2201454611], [-138482803, 60799218, -8301963, 336145, 12770498880, -39759840096, 137706283798, -114471665197, 40839758543], [1277299265, -570353328, 77732697, -3233989, 4579785574, 137706283798, -468378341913, 496836317416, -176178735286], [-1659063048, 743613121, -101795822, 4242002, 6194432069, -114471665197, 496836317416, -568753318902, 217607019404], [738801047, -332322918, 45599999, -1905491, 2201454611, 40839758543, -176178735286, 217607019404, -87535137954]], [[-2320, 309, 2094555, -18358015, 41005055, -31853405, 7994770], [309, -42, -280825, 2478657, -5544494, 4313116, -1082597], [2094555, -280825, -17633569237, 68331414871, -98257219069, 57844252388, -11857056688], [-18358015, 2478657, 68331414871, -386419714394, 639788886224, -409597192013, 88977219250], [41005055, -5544494, -98257219069, 639788886224, -1165987864444, 790351931730, -178440325786], [-31853405, 4313116, 57844252388, -409597192013, 790351931730, -557601472359, 129420304673], [7994770, -1082597, -11857056688, 88977219250, -178440325786, 129420304673, -30657230495]], [[-36507921657, 91375966829, -70701496517, 16913368344], [91375966829, -255004445919, 209179749887, -51872426986], [-70701496517, 209179749887, -178530482613, 45437557527], [16913368344, -51872426986, 45437557527, -11773954241]]]
def Y : Blocks := encode [[[-35157056, 14579689, -1851629, 87022, 40810037, 68128232, 398324788, -337459729, 453786797], [14579689, -804688, 370884, 40433, -20760292, -39245433, -165582246, 114634520, -183900931], [-1851629, 370884, -104342, -2019, 2464188, 4916024, 18521715, -11542195, 20359169], [87022, 40433, -2019, 262, -156495, -321003, -1034505, 537518, -1119682], [40810037, -20760292, 2464188, -156495, -24369891, -28866764, -578516008, 650515600, -660343787], [68128232, -39245433, 4916024, -321003, -28866764, -260913771, -22603152, -383113767, -221087350], [398324788, -165582246, 18521715, -1034505, -578516008, -22603152, -8600485032, 10248441002, -9173281471], [-337459729, 114634520, -11542195, 537518, 650515600, -383113767, 10248441002, -13455792111, 10961763406], [453786797, -183900931, 20359169, -1119682, -660343787, -221087350, -9173281471, 10961763406, -10363731577]], [[-859166, 8574, 536341, -7180743, 24638568, -28003228, 14448892], [8574, -3477, -118125, 502303, -2259459, 2447167, -1408235], [536341, -118125, -71577515, 573915224, -1484064836, 1544752816, -552508391], [-7180743, 502303, 573915224, -5037947366, 13646658511, -14458167123, 5286663218], [24638568, -2259459, -1484064836, 13646658511, -37662423603, 40549857676, -15070103370], [-28003228, 2447167, 1544752816, -14458167123, 40549857676, -44146269115, 16654803381], [14448892, -1408235, -552508391, 5286663218, -15070103370, 16654803381, -6446577911]], [[-465548587, 2068026337, -2740655866, 1083972965], [2068026337, -9211858316, 12366948639, -4949848629], [-2740655866, 12366948639, -16724493345, 6779203979], [1083972965, -4949848629, 6779203979, -2787508655]]]
def weights : Row := [1,3,5]
def block (f : Nat → Nat → Nat → Int) : Blocks :=
  List.zipWith (fun a g => g.map fun u => g.map fun v => residue (f a u v)) [0,1,2] basis
def rawMom (u v k : Nat) := moment (exp2 (u+v)) (u%11 + v%11 + k) * D
def mom (u v k : Nat) : Int := Int.ofNat (rawMom u v k / scale)
def validMoments := basis.all fun g => g.all fun u => g.all fun v =>
  [0,1,2].all fun k => rawMom u v k % (8*scale) == 0
def S := block fun _ u v => mom u v 2
def H := block fun a u v =>
  let m : Int := Int.ofNat (v%11)
  let y : Int := Int.ofNat (1 + 7*(v/11))
  let z : Int := Int.ofNat (a*(a+1))
  (4*(z-m*(m+1))*mom u v 0 + 4*((m+1)*y-6)*mom u v 1 - y*y*mom u v 2)/8

-- The sum of absolute entries is submultiplicative. Every W/J input
-- product uses at most four geminals and two overlaps. Including all
-- 1089 kernel positions and angular factors, the coefficient bound is
-- 2^(4*48 + 2*320 + 320 + 11 + 8) < B/4, also for negative terms.
def norm (a : Blocks) := ((a.flatten.flatten.map fun v => (signed v).natAbs).foldl Nat.add 0)
-- A trace has at most four geminals, four overlaps/H and weight <= 5:
-- 2^(4*48 + 4*320 + 3) < B/2. Lift residues at traces and before packing.
def dot : Row → Row → Nat
  | x::xs, y::ys => x*y + dot xs ys
  | _, _ => 0
def trans (a : Mat) : Mat :=
  (List.range a.length).map fun j => a.map fun r => r[j]?.getD 0
def mul (a b : Mat) : Mat :=
  let cols := trans b
  a.map fun r => cols.map fun c => dot r c % base
def mm (a b : Blocks) := List.zipWith mul a b
def sand (a b : Blocks) := mm (mm a S) b
def tr (a b : Blocks) : Int :=
  signed (dot weights (List.zipWith (fun p q => dot p.flatten q.flatten) a b))

-- S and H are symmetric, so trace uses the same index order on both sides.
-- Evaluate a block at (B^r,B^s). J uses (1,1) and (33,33) to form
-- two independent densities. W uses (33,1) on both sides.
def powers (r : Nat) : List Row := basis.map fun g => g.map fun i => 1 <<< (bits*r*i)
def packOne (x y : Row) (m : Mat) : Int :=
  Int.ofNat (dot x (m.map fun row => dot y (row.map centered))) -
  Int.ofNat (bias * x.sum * y.sum)
def pack (r s : Nat) (a : Blocks) : List Int :=
  List.zipWith (fun f m => f m) (List.zipWith packOne (powers r) (powers s)) a
def direct (r : Nat) (a : Blocks) : Int :=
  match pack r r a with
  | [p,q,t] => p + 3*q + 5*t
  | _ => 0
def J (a b : Blocks) : Int := digit (K0 * direct 33 a * direct 1 b)
-- Angular multipliers are 35*(2a+1)*(2b+1)*c_L/(2L+1).
def W (a b : Blocks) : Int :=
  match pack 33 1 a, pack 33 1 b with
  | [p,q,r], [x,y,z] =>
    digit (K0 * (35*p*x + 105*q*y + 175*r*z)
         + K1 * (35*(p*y + q*x) + 70*(q*z + r*y))
         + K2 * (35*(p*z + r*x) + 42*q*y + 50*r*z)
         + K3 * (45*(q*z + r*y)) + K4 * (50*r*z)) / 35
  | _, _ => 0

structure Parts where
  mass : Int
  one : Int
  within : Int
  between : Int
def piece (C E F G : Blocks) : Parts :=
  let cf := sand C F
  let eg := sand E G
  let cg := sand C G
  let fe := sand F E
  let feg := sand fe G
  let cgef := sand cg (sand E F)
  let m := tr eg S
  ⟨tr cf S*m - tr cgef S, 4*(tr cf H*m - tr cgef H),
   (D : Int)*(2*W C F*m - 4*W C feg),
   (D : Int)*(4*J cf eg - 2*W cg fe)⟩
def parts : List Parts :=
  [piece X Y X Y, piece X Y Y X, piece Y X X Y, piece Y X Y X]
def total (f : Parts → Int) : Int := (parts.map f).foldl Int.add 0
def mass := total Parts.mass
def one := total Parts.one
def within := total Parts.within
def between := total Parts.between
def numerator := one + within + between

def massExact : Int := 137826130766888338335830813024590769034667022229016278977472992588960048540262242483424670669030027935548956763693133327112886242695597327716771110054988837247787348969305979365987718940910812275952809236988963061760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def numeratorExact : Int := -1033286403434189226998138153263176772963341265470975971271474742314700437229885856772892946346389048325440598052502023682717758392992898390788269983274887830567006815781147181095321350623799535303437339260875532337145631161636247664890802798603844714496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def gapExact : Int := 57227610600836382391570077964284753095323979817372589008370770758706128450981490426092362877414603567910797966463334295398688957565647454131788521770897180005240564043383446205098470617872718680467749226824193483798081812383244540139930192235724800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def oneExact : Int := -1403747359600371252241276771058169540479700121613885179833754344762975324188776912726134095628343759215930636432035267934283051388280649715121840120768317060963493400592060802071723771601852261513517070187274551951360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def withinExact : Int := 234630740970259660828167028145204390257435439553667885905505620931718097128890938397633549303188173099188494695491367420809472895743791377452042281819941462536273337261682485329211648831819630988292792727672771703021580286084872380698825982680332500992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def betweenExact : Int := 135830215195922364414971589649788377258923416589241322656773981516556789830000117555607599978766537791301543684041876830755820099543959946881527855673487767860213247549231135647190772146233095221786938198726247911192788552278879954410371218715822784512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem liCert :
    validKernels = true ∧ norm X < (1 <<< 48) ∧ norm Y < (1 <<< 48) ∧
    validMoments = true ∧ norm S < (1 <<< 320) ∧ norm H < (1 <<< 320) ∧
    0 < mass ∧ 50000 * numerator ≤ -374851 * mass ∧
    mass = massExact ∧ numerator = numeratorExact ∧
    -374851 * mass - 50000 * numerator = gapExact ∧
    one = oneExact ∧ within = withinExact ∧ between = betweenExact := by
  decide +kernel

end AtomicIonization.Unconditional.RealLiAnionCert
