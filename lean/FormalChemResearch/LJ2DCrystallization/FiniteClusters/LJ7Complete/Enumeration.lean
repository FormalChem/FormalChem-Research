module

public import Mathlib.Data.List.Sort

@[expose] public section

set_option synthInstance.maxSize 100000

namespace MorseAnd2DLJ.Seven
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def code3 (s t u : Bool) : Nat :=
  s.toNat + 2*(t.toNat + 2*(u.toNat + 2*(0)))

def code6 (p q r s t u : Bool) : Nat :=
  p.toNat + 2*(q.toNat + 2*(r.toNat + 2*(s.toNat + 2*(t.toNat + 2*(u.toNat + 2*(0))))))

def code10 (l m n o p q r s t u : Bool) : Nat :=
  l.toNat + 2*(m.toNat + 2*(n.toNat + 2*(o.toNat + 2*(p.toNat + 2*(q.toNat + 2*(r.toNat + 2*(s.toNat + 2*(t.toNat + 2*(u.toNat + 2*(0))))))))))

def code15 (g h i j k l m n o p q r s t u : Bool) : Nat :=
  g.toNat + 2*(h.toNat + 2*(i.toNat + 2*(j.toNat + 2*(k.toNat + 2*(l.toNat + 2*(m.toNat + 2*(n.toNat + 2*(o.toNat + 2*(p.toNat + 2*(q.toNat + 2*(r.toNat + 2*(s.toNat + 2*(t.toNat + 2*(u.toNat + 2*(0)))))))))))))))

def code (a b c d e f g h i j k l m n o p q r s t u : Bool) : Nat :=
  a.toNat + 2*(b.toNat + 2*(c.toNat + 2*(d.toNat + 2*(e.toNat + 2*(f.toNat + 2*(g.toNat + 2*(h.toNat + 2*(i.toNat + 2*(j.toNat + 2*(k.toNat + 2*(l.toNat + 2*(m.toNat + 2*(n.toNat + 2*(o.toNat + 2*(p.toNat + 2*(q.toNat + 2*(r.toNat + 2*(s.toNat + 2*(t.toNat + 2*(u.toNat + 2*(0)))))))))))))))))))))

-- Least masks in lexicographic edge order, with bit zero for (0,1).
def representatives : List Nat := [0, 1, 3, 7, 15, 31, 63, 67, 68, 69, 71, 76, 77, 79, 92, 93, 95, 124, 125, 127, 198, 199, 202, 203, 206, 207, 216, 217, 218, 219, 222, 223, 248, 249, 250, 251, 254, 255, 462, 463, 470, 471, 478, 479, 498, 499, 502, 503, 510, 511, 990, 991, 1006, 1007, 1022, 2247, 2248, 2249, 2251, 2255, 2264, 2265, 2267, 2271, 2296, 2297, 2299, 2303, 2319, 2320, 2321, 2323, 2326, 2327, 2335, 2352, 2353, 2355, 2358, 2359, 2367, 2380, 2381, 2383, 2387, 2388, 2389, 2390, 2391, 2396, 2397, 2399, 2416, 2417, 2419, 2420, 2421, 2422, 2423, 2428, 2429, 2431, 2510, 2511, 2518, 2519, 2520, 2521, 2522, 2523, 2526, 2527, 2544, 2545, 2546, 2547, 2550, 2551, 2552, 2553, 2554, 2555, 2558, 2840, 2841, 2842, 2843, 2846, 2847, 2856, 2857, 2858, 2859, 2862, 2863, 2872, 2873, 2874, 2875, 2878, 2879, 2906, 2907, 2908, 2909, 2910, 2911, 2922, 2923, 2924, 2925, 2926, 2927, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 3038, 3054, 3064, 3065, 3066, 3896, 3897, 3898, 3899, 3902, 3962, 3964, 6543, 6549, 6551, 6559, 6576, 6577, 6579, 6581, 6583, 6607, 6612, 6613, 6615, 6620, 6621, 6640, 6641, 6643, 6644, 6645, 6652, 6808, 6809, 6811, 6812, 6813, 6815, 6820, 6821, 6823, 6824, 6825, 6826, 6827, 6828, 6829, 6830, 6831, 6840, 6841, 6843, 6844, 6845, 6875, 6876, 6877, 6887, 6890, 6891, 6892, 6893, 6894, 6904, 6905, 6908, 7068, 7069, 7070, 7084, 7085, 7086, 7088, 7089, 7090, 7091, 7092, 7093, 7094, 7100, 7152, 7153, 7154, 7156, 7740, 7741, 7804, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 15260, 15276, 15796, 39376, 39377, 39379, 39408, 39409, 39441, 39443, 39447, 39455, 39456, 39457, 39458, 39459, 39462, 39463, 39470, 39471, 39473, 39475, 39479, 39509, 39511, 39516, 39517, 39518, 39522, 39523, 39524, 39525, 39526, 39527, 39532, 39533, 39534, 39536, 39537, 39538, 39539, 39540, 39541, 39542, 39548, 39642, 39654, 39658, 39664, 39665, 39666, 39672, 39920, 40496, 40497, 40498, 40499, 40502, 40562, 40564, 41952, 41953, 41954, 41955, 41958, 41964, 42047, 42096, 42097, 42099, 42100, 42101, 42103, 42108, 42109, 42218, 42219, 42220, 42221, 42222, 42232, 42233, 42234, 42412, 42413, 42414, 42418, 42419, 42422, 43814, 43815, 43821, 43868, 43878, 43884, 43888, 43889, 43892, 44008, 44280, 44336, 44337, 44339, 44340, 44341, 44342, 44348, 44404, 44460, 44466, 44472, 44856, 48048, 48560, 48689, 48690, 48692, 58931, 375841]

def survivors : List Nat := [0, 1, 3, 7, 67, 68, 69, 71, 76, 77, 92, 198, 199, 202, 203, 206, 216, 217, 218, 248, 462, 470, 498, 2247, 2248, 2249, 2251, 2264, 2265, 2296, 2320, 2321, 2323, 2326, 2352, 2353, 2380, 2381, 2387, 2388, 2389, 2390, 2396, 2416, 2417, 2420, 2510, 2518, 2520, 2522, 2544, 2546, 2552, 2840, 2841, 2842, 2856, 2857, 2858, 2872, 2906, 2908, 2922, 2924, 2936, 3896, 6549, 6576, 6577, 6612, 6620, 6640, 6644, 6808, 6809, 6812, 6820, 6821, 6824, 6825, 6826, 6828, 6840, 6876, 6892, 6904, 7068, 7084, 7088, 7090, 7092, 7860, 7864, 39376, 39408, 39441, 39443, 39456, 39457, 39458, 39459, 39462, 39473, 39509, 39516, 39524, 39525, 39532, 39536, 39537, 39540, 39664, 39672, 40496, 40497, 40498, 40564, 42096, 42097, 42100, 42218, 42220, 42232, 42412, 42418, 43814, 43868, 43884, 43888, 43892, 44280, 44336, 44337, 44340, 44404, 44466, 44472, 44856, 48048, 48560, 48689, 48692, 375841]

theorem sizes : representatives.length = 374 ∧
    survivors.length = 143 := by
  decide +kernel

theorem nodup : representatives.Nodup ∧ survivors.Nodup := by
  constructor
  · exact (List.isChain_iff_pairwise.mp
      (by decide +kernel : representatives.IsChain (· < ·))).nodup
  · exact (List.isChain_iff_pairwise.mp
      (by decide +kernel : survivors.IsChain (· < ·))).nodup

set_option synthInstance.maxSize 50000 in
set_option maxHeartbeats 160000000 in
theorem census :
    ∀ s t u : Bool,
    code3 s t u ≤ code3 t u s →
    code3 s t u ≤ code3 s u t →
    ∀ p q r : Bool,
    code6 p q r s t u ≤ code6 p s t q r u →
    code6 p q r s t u ≤ code6 q p r s u t →
    code6 p q r s t u ≤ code6 p r q t s u →
    ∀ l m n o : Bool,
    code10 l m n o p q r s t u ≤ code10 l p q r m n o s t u →
    code10 l m n o p q r s t u ≤ code10 m l o n p t s r q u →
    code10 l m n o p q r s t u ≤ code10 l n m o q p r s u t →
    code10 l m n o p q r s t u ≤ code10 m l n o p s t q r u →
    code10 l m n o p q r s t u ≤ code10 r q l p u o t n s m →
    ∀ g h i j k : Bool,
    code15 g h i j k l m n o p q r s t u ≤ code15 g l m n o h i j k p q r s t u →
    code15 g h i j k l m n o p q r s t u ≤ code15 h g j i k l q p r n m o s u t →
    code15 g h i j k l m n o p q r s t u ≤ code15 g i h j k m l n o p s t q r u →
    code15 g h i j k l m n o p q r s t u ≤ code15 h g i k j l p r q m o n t s u →
    code15 g h i j k l m n o p q r s t u ≤ code15 g h j i k l n m o q p r s u t →
    code15 g h i j k l m n o p q r s t u ≤ code15 l g o m n h r p q k i j t u s →
    code15 g h i j k l m n o p q r s t u ≤ code15 g i h k j m l o n p t s r q u →
    code15 g h i j k l m n o p q r s t u ≤ code15 p h l r q i m t s g k j o n u →
    code15 g h i j k l m n o p q r s t u ≤ code15 i j h g k s p m t q n u l r o →
    code15 g h i j k l m n o p q r s t u ≤ code15 g l n m o h j i k q p r s u t →
    code15 g h i j k l m n o p q r s t u ≤ code15 g l m o n h i k j p r q t s u →
    code15 g h i j k l m n o p q r s t u ≤ code15 h g i j k l p q r m n o s t u →
    code15 g h i j k l m n o p q r s t u ≤ code15 k h i j g r t u o p q l s m n →
    ∀ a b c d e f : Bool,
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat+j.toNat+k.toNat+l.toNat+m.toNat+n.toNat+o.toNat+p.toNat+q.toNat+r.toNat+s.toNat+t.toNat+u.toNat ≤ 9 →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a g h i j k b c d e f l m n o p q r s t u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code b a d c f e g m l o n i h k j p t s r q u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a c b e d f h g j i k l q p r n m o s u t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a b d c e f g i h j k m l n o p s t q r u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a c b d f e h g i k j l p r q m o n t s u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a g h i k j b c d f e l m o n p r q t s u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code b a c e d f g l n m o h j i k q p r s u t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code b a d c e f g m l n o i h j k p s t q r u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a c b d e f h g i j k l p q r m n o s t u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a h g j i k c b e d f l q p r n m o s u t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code g b m l o n a i h k j d c f e p t s r q u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code g b n o l m a j k h i e f c d u q s r t p →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code l q c h r p n b g o m e j u s a f d k i t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code c d b a e f p l h q r m i s t g n o j k u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a g i h j k b d c e f m l n o p s t q r u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a b c e d f g h j i k l n m o q p r s u t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code b a e f c d g n o l m j k h i u q s r t p →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code b a c d f e g l m o n h i k j p r q t s u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code e d c b a f s q n j u p m i t l h r g o k →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code f e d c b a u t r o k s q n j p m i l h g →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a g i h k j b d c f e m l o n p t s r q u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code l g b o m n h c r p q a k i j f d e t u s →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a k h j i g f c e d b r u t o q p l s n m →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code u q s n j e r t o k f p l h c m i d g b a →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code h a g j k i c l q r p b e f d n o m u s t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code a e c d b f j h i g k q s n u p l r m t o →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code b a c d e f g l m n o h i j k p q r s t u →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code l b g n m o c h q p r a e d f j i k s u t →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code u q e s j n r f t k o c p h l d a b i m g →
    code a b c d e f g h i j k l m n o p q r s t u ≤ code q r h l c p u j n e s k o f t g a i b m d →
    code a b c d e f g h i j k l m n o p q r s t u ∈ representatives ∧
    (a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat ≤ 3 →
     a.toNat+g.toNat+h.toNat+i.toNat+j.toNat+k.toNat ≤ 3 →
     b.toNat+g.toNat+l.toNat+m.toNat+n.toNat+o.toNat ≤ 3 →
     c.toNat+h.toNat+l.toNat+p.toNat+q.toNat+r.toNat ≤ 3 →
     a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat+j.toNat+k.toNat+l.toNat+m.toNat+n.toNat+o.toNat ≤ 8 →
     code a b c d e f g h i j k l m n o p q r s t u ∈ survivors) := by
  intro s t u
  cases s <;> cases t <;> cases u <;> decide +kernel

end MorseAnd2DLJ.Seven
