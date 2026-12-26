module
public import Hamming.AllChanges
public import Hamming.Diagonal
public import Hamming.OrbitDef
public import Hamming.FormulaDef

@[expose] public section
namespace Hamming.Assembly

open Formula Orbit
open scoped Classical
noncomputable section

variable {a b c d e f k : ℕ}

/-- A minimum distance-equalizer set, with no assumption on the order of the axes. -/
def Basis (S : Finset (Point a b c)) : Prop :=
  Equalizes S ∧ ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card

def N (x y n : ℕ) : ℕ := Fintype.card {S : Finset (Point x y n) // Basis S}

theorem basis_iff (h : Exact a b c k) (S : Finset (Point a b c)) :
    Basis S ↔ Equalizes S ∧ S.card = k := by
  obtain ⟨⟨T,ht,ct⟩,lower⟩ := h
  constructor
  · rintro ⟨hs,small⟩
    exact ⟨hs,le_antisymm ((small T ht).trans ct.le) (lower S hs)⟩
  · rintro ⟨hs,cs⟩
    exact ⟨hs, fun U hu => cs.le.trans (lower U hu)⟩

private theorem transport (g : Point a b c ≃ Point d e f)
    (hd : ∀ x y, dist (g x) (g y) = dist x y) (S : Finset (Point a b c)) :
    Equalizes S ↔ Equalizes (g.finsetCongr S) := by
  have mem (x) : g x ∈ g.finsetCongr S ↔ x ∈ S := by
    rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · intro hs x hx y hy ne
    obtain ⟨u,rfl⟩ := g.surjective x
    obtain ⟨v,rfl⟩ := g.surjective y
    obtain ⟨z,hz,eq⟩ := hs u (mt (mem u).mpr hx) v (mt (mem v).mpr hy)
      (mt (congrArg g) ne)
    exact ⟨g z,(mem z).mpr hz,by rw [hd,hd,eq]⟩
  · intro hs x hx y hy ne
    obtain ⟨w,hw,eq⟩ := hs (g x) (mt (mem x).mp hx) (g y) (mt (mem y).mp hy)
      (fun eq => ne (g.injective eq))
    obtain ⟨z,rfl⟩ := g.surjective w
    exact ⟨z,(mem z).mp hw,by rwa [hd,hd] at eq⟩

private theorem transfer (g : Point a b c ≃ Point d e f)
    (hd : ∀ x y, dist (g x) (g y) = dist x y) :
    N a b c = N d e f ∧ ∀ i, Exact d e f i → Exact a b c i := by
  have card (S) : (g.finsetCongr S).card = S.card := Finset.card_map _
  have eq := transport g hd
  constructor
  · unfold N
    refine Fintype.card_congr (Equiv.subtypeEquiv g.finsetCongr ?_)
    intro S
    unfold Basis
    rw [eq, card]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h T ht
      obtain ⟨U,rfl⟩ := g.finsetCongr.surjective T
      rw [card]
      exact h U ((eq U).mpr ht)
    · intro h U hu
      exact (h _ ((eq U).mp hu)).trans (card U).le
  · rintro i ⟨⟨T,ht,ct⟩,hl⟩
    obtain ⟨S,rfl⟩ := g.finsetCongr.surjective T
    exact ⟨⟨S,(eq S).mpr ht,(card S).symm.trans ct⟩,
      fun U hu => (hl _ ((eq U).mp hu)).trans (card U).le⟩

private abbrev swap12 (x y n : ℕ) : Point x y n ≃ Point y x n :=
    ⟨fun p => (p.2.1,p.1,p.2.2), fun p => (p.2.1,p.1,p.2.2), fun _ => rfl, fun _ => rfl⟩

private theorem iso12 (x y n : ℕ) (p q : Point x y n) :
    dist (swap12 x y n p) (swap12 x y n q) = dist p q := by
  simp only [dist, swap12, Equiv.coe_fn_mk]
  rw [Nat.add_comm (if p.2.1 = q.2.1 then 0 else 1)]

theorem exchange12 (x y n : ℕ) :
    N x y n = N y x n ∧ ∀ i, Exact y x n i → Exact x y n i :=
  transfer _ (iso12 x y n)

private abbrev swap23 (x y n : ℕ) : Point x y n ≃ Point x n y :=
    ⟨fun p => (p.1,p.2.2,p.2.1), fun p => (p.1,p.2.2,p.2.1), fun _ => rfl, fun _ => rfl⟩

private theorem iso23 (x y n : ℕ) (p q : Point x y n) :
    dist (swap23 x y n p) (swap23 x y n q) = dist p q := by
  simp only [dist, swap23, Equiv.coe_fn_mk]
  rw [Nat.add_right_comm]

theorem exchange23 (x y n : ℕ) :
    N x y n = N x n y ∧ ∀ i, Exact x n y i → Exact x y n i :=
  transfer _ (iso23 x y n)

private theorem unsort (P : ℕ → ℕ → ℕ → Prop)
    (ab : ∀ x y z, P y x z → P x y z) (bc : ∀ x y z, P x z y → P x y z)
    (sorted : ∀ x y z, k ≤ x → x ≤ y → y ≤ z → P x y z)
    (h : k ≤ min (min a b) c) : P a b c := by
  rcases Nat.le_total a b with h₁|h₁
  · rcases Nat.le_total b c with h₂|h₂
    · exact sorted a b c (by omega) h₁ h₂
    rcases Nat.le_total a c with h₃|h₃
    · exact bc _ _ _ (sorted a c b (by omega) h₃ h₂)
    exact bc _ _ _ (ab _ _ _ (sorted c a b (by omega) h₃ h₁))
  · rcases Nat.le_total a c with h₂|h₂
    · exact ab _ _ _ (sorted b a c (by omega) h₁ h₂)
    rcases Nat.le_total b c with h₃|h₃
    · exact ab _ _ _ (bc _ _ _ (sorted b c a (by omega) h₃ h₂))
    exact ab _ _ _ (bc _ _ _ (ab _ _ _ (sorted c b a (by omega) h₃ h₁)))

def size (u : Row) : ℕ := value (minSide u) (minSide u) (minSide u)

theorem exact_min {u : Row} (h : 3 ≤ minSide u) :
    Exact u.1 u.2.1 u.2.2 (size u) := by
  refine unsort (fun x y z => Exact x y z (size (x,y,z))) ?_ ?_ ?_ h
  · intro x y z hi
    have eq : size (x,y,z) = size (y,x,z) := by simp only [size,minSide,min_comm x y]
    rw [eq]
    exact (exchange12 x y z).2 _ hi
  · intro x y z hi
    have eq : size (x,y,z) = size (x,z,y) := by simp only [size,minSide,min_right_comm x y z]
    rw [eq]
    exact (exchange23 x y z).2 _ hi
  · intro x y z hx hxy hyz
    have eq : size (x,y,z) = value x y z := by
      simp [size,minSide,min_eq_left hxy,min_eq_left (hxy.trans hyz),value,show x ≠ 2 by omega]
    rw [eq]
    exact dimension (by omega) hxy hyz

theorem large_count (h : 7 ≤ min (min a b) c) :
    N a b c = Changes.count a b c := by
  have eq : N a b c = (Nat.factorial 7)^2 * a.choose 7 * b.choose 7 * c.choose 7 := by
    refine unsort (fun x y z => N x y z =
      (Nat.factorial 7)^2 * x.choose 7 * y.choose 7 * z.choose 7) ?_ ?_ ?_ h
    · intro x y z hi
      rw [(exchange12 x y z).1,hi,Nat.mul_right_comm _ (Nat.choose y 7) (Nat.choose x 7)]
    · intro x y z hi
      rw [(exchange23 x y z).1,hi,Nat.mul_right_comm _ (Nat.choose z 7) (Nat.choose y 7)]
    · intro x y z ha hab hbc
      rw [← seven_minimum_count ha hab hbc]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  rw [eq,show (Nat.factorial 7)^2 = 25401600 by decide]
  rw [Changes.count,Changes.F,Changes.table,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [Changes.diagonal,Changes.sumTerms,Changes.basis]

theorem binary_count (hb : 2 ≤ b) (hc : 2 ≤ c) : N 2 b c = Binary.number b c := by
  have h : Exact 2 b c (b*c) := by
    rcases Nat.le_total b c with h|h
    · exact binary_exact hb h
    rw [Nat.mul_comm]
    exact (exchange23 2 b c).2 _ (binary_exact hc h)
  exact Fintype.card_congr (Equiv.subtypeEquivRight (basis_iff h))

private def Separated (x y n : ℕ) : Prop :=
  ∀ S : Finset (Point x y n), Equalizes S → S.card = 7 →
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = 3

private theorem separated_of_iso (g : Point a b c ≃ Point d e f)
    (hd : ∀ x y, dist (g x) (g y) = dist x y) (h : Separated d e f) :
    Separated a b c := by
  intro S he hk p hp q hq ne
  have sub (x) (hx : x ∈ S) : g x ∈ g.finsetCongr S :=
    Finset.mem_map.mpr ⟨x,hx,rfl⟩
  rw [← hd]
  exact h _ ((transport g hd _).mp he) ((Finset.card_map _).trans hk)
    _ (sub _ hp) _ (sub _ hq) (fun e => ne (g.injective e))

theorem seven_dist (h : 7 ≤ min (min a b) c) (S : Finset (Point a b c))
    (he : Equalizes S) (hk : S.card = 7) :
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = 3 := by
  suffices hs : Separated a b c from hs S he hk
  refine unsort Separated ?_ ?_ ?_ h
  · exact fun x y z => separated_of_iso _ (iso12 x y z)
  · exact fun x y z => separated_of_iso _ (iso23 x y z)
  · intro x y z hx hxy hyz T eq card p hp q hq ne
    obtain ⟨h₁,h₂,h₃⟩ := (seven_iff hx hxy hyz T card).mp eq
    simp [dist, show p.1 ≠ q.1 from fun e => ne (h₁ hp hq e),
      show p.2.1 ≠ q.2.1 from fun e => ne (h₂ hp hq e),
      show p.2.2 ≠ q.2.2 from fun e => ne (h₃ hp hq e)]

end
end Hamming.Assembly
