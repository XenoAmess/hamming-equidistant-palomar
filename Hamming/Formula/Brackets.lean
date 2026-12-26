module
public import Hamming.Formula.Target

@[expose] public section
namespace Hamming.Formula

open Changes (Term)
open Sum (inl inr)

def seven : List Term :=
  [(729, inl ⟨3, by decide⟩, inl ⟨3, by decide⟩, inr ⟨3, by decide⟩),
   (26244, inl ⟨3, by decide⟩, inr ⟨3, by decide⟩, inr ⟨3, by decide⟩),
   (39123, inr ⟨3, by decide⟩, inr ⟨3, by decide⟩, inr ⟨3, by decide⟩),
   (36, inr ⟨3, by decide⟩, inr ⟨3, by decide⟩, inr ⟨4, by decide⟩),
   (48600, inr ⟨3, by decide⟩, inl ⟨5, by decide⟩, inl ⟨5, by decide⟩)]

def eight : List Term :=
  [(2304, inl ⟨3, by decide⟩, inl ⟨3, by decide⟩, inr ⟨4, by decide⟩),
   (153600, inr ⟨4, by decide⟩, inl ⟨5, by decide⟩, inl ⟨5, by decide⟩)]

def nine : List Term :=
  [(20844, inl ⟨3, by decide⟩, inl ⟨3, by decide⟩, inl ⟨3, by decide⟩),
   (6165, inl ⟨3, by decide⟩, inl ⟨3, by decide⟩, inr ⟨5, by decide⟩),
   (362880, inl ⟨3, by decide⟩, inl ⟨3, by decide⟩, inl ⟨9, by decide⟩),
   (60480, inl ⟨3, by decide⟩, inl ⟨4, by decide⟩, inl ⟨7, by decide⟩),
   (21600, inl ⟨3, by decide⟩, inl ⟨5, by decide⟩, inl ⟨5, by decide⟩),
   (10800, inl ⟨3, by decide⟩, inr ⟨5, by decide⟩, inr ⟨5, by decide⟩),
   (3175200, inl ⟨3, by decide⟩, inl ⟨7, by decide⟩, inl ⟨7, by decide⟩),
   (411000, inl ⟨5, by decide⟩, inl ⟨5, by decide⟩, inr ⟨5, by decide⟩),
   (41150592000, inl ⟨5, by decide⟩, inl ⟨9, by decide⟩, inl ⟨9, by decide⟩),
   (54000, inr ⟨5, by decide⟩, inr ⟨5, by decide⟩, inr ⟨5, by decide⟩),
   (362880000, inl ⟨6, by decide⟩, inl ⟨6, by decide⟩, inl ⟨7, by decide⟩),
   (3483648000, inl ⟨6, by decide⟩, inl ⟨6, by decide⟩, inl ⟨8, by decide⟩),
   (5225472000, inl ⟨6, by decide⟩, inl ⟨6, by decide⟩, inl ⟨9, by decide⟩),
   (30989952000, inl ⟨6, by decide⟩, inl ⟨7, by decide⟩, inl ⟨7, by decide⟩),
   (146313216000, inl ⟨6, by decide⟩, inl ⟨7, by decide⟩, inl ⟨8, by decide⟩),
   (146313216000, inl ⟨6, by decide⟩, inl ⟨7, by decide⟩, inl ⟨9, by decide⟩),
   (536481792000, inl ⟨6, by decide⟩, inl ⟨8, by decide⟩, inl ⟨8, by decide⟩),
   (438939648000, inl ⟨6, by decide⟩, inl ⟨8, by decide⟩, inl ⟨9, by decide⟩),
   (329204736000, inl ⟨6, by decide⟩, inl ⟨9, by decide⟩, inl ⟨9, by decide⟩)]

def brackets (m : ℕ) : List Term :=
  if m = 3 then seven else if m = 4 then eight else nine

/-- Deduplicate symbols before evaluating, even if some orders coincide. -/
def expand (t : Term) : List Term :=
  let (q,x,y,z) := t
  ([(q,x,y,z),(q,x,z,y),(q,y,x,z),(q,y,z,x),(q,z,x,y),(q,z,y,x)] : List Term).eraseDups

def bracket (u v : Row) (t : Term) : ℕ := ((expand t).map (product u v)).sum

set_option maxRecDepth 10000 in
theorem twenty_six :
    seven.length + eight.length + nine.length = 26 ∧
    seven.flatMap expand = Changes.table7 ∧
    eight.flatMap expand = Changes.table8 ∧
    nine.flatMap expand = Changes.table9 :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem table_eq {m : ℕ} (hm : 3 ≤ m) (bm : m ≤ 6) :
    (brackets m).flatMap expand = Changes.table m := by
  obtain rfl|rfl|rfl|rfl : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  · exact twenty_six.2.1
  · exact twenty_six.2.2.1
  · exact twenty_six.2.2.2
  · exact twenty_six.2.2.2

theorem as_brackets {u : Row} (v : Row) (h : 3 ≤ minSide u) (b : minSide u ≤ 6) :
    surviving u v = ((brackets (minSide u)).map (bracket u v)).sum := by
  change ((Changes.table (minSide u)).map (product u v)).sum = _
  rw [← table_eq h b]
  generalize brackets (minSide u) = T
  induction T with
  | nil => rfl
  | cons t T ih => simp [bracket, ih]

end Hamming.Formula
