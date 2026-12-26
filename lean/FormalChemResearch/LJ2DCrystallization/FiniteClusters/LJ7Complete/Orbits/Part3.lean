module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Orbits.Part2

@[expose] public section




set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192



def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid (m : ℕ) : Prop :=
  _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree (adjacency m)) ≤ 18 ∧ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_identify (signature (adjacency m)) = m

instance (m : ℕ) : Decidable (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m) := by unfold _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid; infer_instance

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group0 : List ℕ := [0, 1, 3, 7, 15, 31, 63, 67, 68, 69, 71, 76, 77, 79, 92, 93, 95, 124, 125, 127, 198, 199]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked0 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group0, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group1 : List ℕ := [202, 203, 206, 207, 216, 217, 218, 219, 222, 223, 248, 249, 250, 251, 254, 255, 462, 463, 470, 471, 478, 479]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked1 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group1, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group2 : List ℕ := [498, 499, 502, 503, 510, 511, 990, 991, 1006, 1007, 1022, 2247, 2248, 2249, 2251, 2255, 2264, 2265, 2267, 2271, 2296, 2297]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked2 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group2, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group3 : List ℕ := [2299, 2303, 2319, 2320, 2321, 2323, 2326, 2327, 2335, 2352, 2353, 2355, 2358, 2359, 2367, 2380, 2381, 2383, 2387, 2388, 2389, 2390]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked3 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group3, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group4 : List ℕ := [2391, 2396, 2397, 2399, 2416, 2417, 2419, 2420, 2421, 2422, 2423, 2428, 2429, 2431, 2510, 2511, 2518, 2519, 2520, 2521, 2522, 2523]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked4 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group4, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group5 : List ℕ := [2526, 2527, 2544, 2545, 2546, 2547, 2550, 2551, 2552, 2553, 2554, 2555, 2558, 2840, 2841, 2842, 2843, 2846, 2847, 2856, 2857, 2858]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked5 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group5, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group6 : List ℕ := [2859, 2862, 2863, 2872, 2873, 2874, 2875, 2878, 2879, 2906, 2907, 2908, 2909, 2910, 2911, 2922, 2923, 2924, 2925, 2926, 2927, 2936]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked6 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group6, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group7 : List ℕ := [2937, 2938, 2939, 2940, 2941, 2942, 3038, 3054, 3064, 3065, 3066, 3896, 3897, 3898, 3899, 3902, 3962, 3964, 6543, 6549, 6551, 6559]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked7 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group7, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group8 : List ℕ := [6576, 6577, 6579, 6581, 6583, 6607, 6612, 6613, 6615, 6620, 6621, 6640, 6641, 6643, 6644, 6645, 6652, 6808, 6809, 6811, 6812, 6813]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked8 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group8, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group9 : List ℕ := [6815, 6820, 6821, 6823, 6824, 6825, 6826, 6827, 6828, 6829, 6830, 6831, 6840, 6841, 6843, 6844, 6845, 6875, 6876, 6877, 6887, 6890]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked9 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group9, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group10 : List ℕ := [6891, 6892, 6893, 6894, 6904, 6905, 6908, 7068, 7069, 7070, 7084, 7085, 7086, 7088, 7089, 7090, 7091, 7092, 7093, 7094, 7100, 7152]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked10 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group10, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group11 : List ℕ := [7153, 7154, 7156, 7740, 7741, 7804, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 15260, 15276, 15796, 39376, 39377, 39379, 39408, 39409, 39441]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked11 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group11, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group12 : List ℕ := [39443, 39447, 39455, 39456, 39457, 39458, 39459, 39462, 39463, 39470, 39471, 39473, 39475, 39479, 39509, 39511, 39516, 39517, 39518, 39522, 39523, 39524]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked12 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group12, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group13 : List ℕ := [39525, 39526, 39527, 39532, 39533, 39534, 39536, 39537, 39538, 39539, 39540, 39541, 39542, 39548, 39642, 39654, 39658, 39664, 39665, 39666, 39672, 39920]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked13 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group13, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group14 : List ℕ := [40496, 40497, 40498, 40499, 40502, 40562, 40564, 41952, 41953, 41954, 41955, 41958, 41964, 42047, 42096, 42097, 42099, 42100, 42101, 42103, 42108, 42109]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked14 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group14, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group15 : List ℕ := [42218, 42219, 42220, 42221, 42222, 42232, 42233, 42234, 42412, 42413, 42414, 42418, 42419, 42422, 43814, 43815, 43821, 43868, 43878, 43884, 43888, 43889]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked15 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group15, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group16 : List ℕ := [43892, 44008, 44280, 44336, 44337, 44339, 44340, 44341, 44342, 44348, 44404, 44460, 44466, 44472, 44856, 48048, 48560, 48689, 48690, 48692, 58931, 375841]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked16 : ∀ m ∈ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group16, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked (m : ℕ) (h : m ∈ representatives) : _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_valid m := by
  change m ∈ (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group0 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group1 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group2 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group3 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group4 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group5 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group6 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group7 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group8 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group9 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group10 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group11 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group12 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group13 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group14 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group15 ++ _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_group16) at h
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked0 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked1 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked2 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked3 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked4 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked5 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked6 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked7 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked8 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked9 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked10 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked11 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked12 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked13 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked14 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked15 m h
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked16 m h

theorem permutation_count : Fintype.card Perm = 5040 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

theorem representatives_nonisomorphic (a b : ℕ) (ha : a ∈ representatives)
    (hb : b ∈ representatives) (p : Perm)
    (e : ∀ i j, adjacency a i j = adjacency b (p i) (p j)) : a = b := by
  have t : signature (adjacency a) = signature (adjacency b) := by
    rw [show adjacency a = (fun i j => adjacency b (p i) (p j)) from funext fun i => funext (e i)]
    exact signature_relabel _ _
  exact (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked a ha).2.symm.trans ((congrArg _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_identify t).trans (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked b hb).2)

theorem adjacency_mask (X : Config 2 7) (i j : Fin 7) (ne : i ≠ j) :
    adjacency (mask X) i j = (edge X i j).toNat := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := readMask X rfl
  have f (a b : Fin 7) : edge X b a = edge X a b := by unfold edge; rw [sym X a b]
  unfold adjacency
  simp only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20]
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | rfl |
    exact congrArg Bool.toNat (f _ _).symm

end
end MorseAnd2DLJ.Seven
