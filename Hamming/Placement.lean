module
public import Hamming.Boxes
public import Hamming.Dimension

@[expose] public section
namespace Hamming.Boxes

variable {a b c d e f i j k : ℕ} {L : List Row}

theorem compress (n : L ≠ []) (bound : ∀ r ∈ L, Inside i j k r) :
    EqualList d e f L ↔ EqualList (min d (i+1)) (min e (j+1)) (min f (k+1)) L := by
  refine ⟨fun h => restrict h (min_le_left ..) (min_le_left ..) (min_le_left ..),
    fun h => extend n h ?_ ?_ ?_⟩
  · intro z hz
    have := (bound z hz).1
    omega
  · intro z hz
    have := (bound z hz).2.1
    omega
  · intro z hz
    have := (bound z hz).2.2
    omega

def encode (x : Point d e f) : Row := (x.1.val, x.2.1.val, x.2.2.val)

theorem encode_inj : Function.Injective (encode (d:=d) (e:=e) (f:=f)) := by
  intro x y h
  simpa [encode, Prod.ext_iff, Fin.val_eq_val] using h

/-- A change of orientation and labels may be any distance-preserving bijection. -/
theorem placed (S : Finset (Point a b c)) (g : Point a b c ≃ Point d e f)
    (iso : ∀ x y, dist (g x) (g y) = dist x y)
    (seen : S.image (encode ∘ g) = L.toFinset) (n : L ≠ []) :
    Equalizes S ↔ EqualList d e f L := by
  let h := encode ∘ g
  have hh : Function.Injective h := encode_inj.comp g.injective
  have hd (x y) : D (h x) (h y) = dist x y := by
    rw [← iso x y]
    simp [h, encode, D, dist, Fin.val_eq_val]
  have mem (x) : x ∈ L ↔ ∃ z ∈ S, h z = x := by
    rw [← List.mem_toFinset, ← seen, Finset.mem_image]
  have onto (x) (hx : Inside d e f x) : ∃ u, h u = x := by
    refine ⟨g.symm (⟨x.1,hx.1⟩, ⟨x.2.1,hx.2.1⟩, ⟨x.2.2,hx.2.2⟩), ?_⟩
    simp [h, encode]
  have fits (x) : Inside d e f (h x) :=
    ⟨(g x).1.isLt, (g x).2.1.isLt, (g x).2.2.isLt⟩
  constructor
  · intro ok x y hx hy
    obtain ⟨u,rfl⟩ := onto x hx
    obtain ⟨v,rfl⟩ := onto y hy
    have hit (z) (hz : z ∈ S) := (mem _).mpr ⟨z,hz,rfl⟩
    by_cases hu : u ∈ S
    · exact ⟨_,hit u hu,.inl rfl⟩
    by_cases hv : v ∈ S
    · exact ⟨_,hit v hv,.inr (.inl rfl)⟩
    by_cases eq : u = v
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil L n
      exact ⟨z,hz,.inr (.inr (by rw [eq]))⟩
    obtain ⟨z,hz,t⟩ := ok u hu v hv eq
    exact ⟨_,hit z hz,.inr (.inr (by rw [hd,hd,t]))⟩
  · intro ok u hu v hv _
    obtain ⟨z,hz,t⟩ := ok _ _ (fits u) (fits v)
    obtain ⟨w,hw,rfl⟩ := (mem _).mp hz
    rcases t with t|t|t
    · exact (hu ((hh t).symm ▸ hw)).elim
    · exact (hv ((hh t).symm ▸ hw)).elim
    · exact ⟨w,hw, by rwa [hd, hd] at t⟩

theorem minimum_flag (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (S : Finset (Point a b c)) (g : Point a b c ≃ Point d e f)
    (iso : ∀ x y, dist (g x) (g y) = dist x y)
    (seen : S.image (encode ∘ g) = L.toFinset) (nd : L.Nodup)
    (len : L.length = value a b c) (bound : ∀ r ∈ L, Inside i j k r) :
    (Equalizes S ∧ ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card) ↔
       EqualList (min d (i+1)) (min e (j+1)) (min f (k+1)) L := by
  have n : L ≠ [] := by
    rintro rfl
    simp only [List.length_nil,value] at len
    have : 0 < b*c := Nat.mul_pos (by omega) (by omega)
    split_ifs at len
    omega
  have card : S.card = value a b c := by
    rw [← Finset.card_image_of_injective _ (encode_inj.comp g.injective), seen,
      List.toFinset_card_of_nodup nd, len]
  rw [← compress n bound, ← placed S g iso seen n]
  exact ⟨And.left, fun ok => ⟨ok, fun T ht => card.le.trans ((dimension ha hab hbc).2 T ht)⟩⟩

end Hamming.Boxes
