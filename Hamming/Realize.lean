module
public import Hamming.Realize.All
public import Hamming.Realize.Lemmas
public import Hamming.Separation

@[expose] public section
namespace Hamming.Realize

open scoped Classical
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem rows_listed : table.map Entry.rows = Template.listed := by rfl

theorem group_pos (e : Entry) (he : e ∈ table) : 0 < e.group :=
  (show ∀ t ∈ table, 0 < t.group by decide +kernel) e he

theorem count : table.length = 219 := by
  rw [← List.length_map (f := Entry.rows), rows_listed, Template.count]

theorem distinct : table.Pairwise (fun t u => ¬ Template.Same t.rows u.rows) :=
  List.pairwise_map.mp (rows_listed.symm ▸ Template.distinct)

theorem realizes_iff (t : Entry) (ht : t ∈ table) (a : ℕ) :
    Realizable t a ↔ a ∈ t.minima := (verified t ht).realizes_iff a

theorem every_appears (t : Entry) (ht : t ∈ table) : ∃ a, Realizable t a := by
  obtain ⟨_,_,_,_,_,_,_,hn,_⟩ := (verified t ht).fields
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨a, (realizes_iff t ht a).mpr ha⟩

def realizing (a : ℕ) : List Entry :=
  table.filter fun t => decide (Realizable t a)

def common (a b : ℕ) : List Entry :=
  table.filter fun t => decide (Realizable t a ∧ Realizable t b)

theorem realizing_eq (a : ℕ) :
    realizing a = table.filter fun t => decide (a ∈ t.minima) := by
  apply List.filter_congr
  intro t ht
  simp [realizes_iff t ht]

theorem common_eq (a b : ℕ) :
    common a b = table.filter fun t => decide (a ∈ t.minima ∧ b ∈ t.minima) := by
  apply List.filter_congr
  intro t ht
  simp [realizes_iff t ht]

theorem counts :
    (realizing 3).length = 136 ∧ (realizing 4).length = 12 ∧
    (realizing 5).length = 42 ∧ (realizing 6).length = 55 ∧
    (common 5 6).length = 26 := by
  simp only [realizing_eq, common_eq]
  decide +kernel

def minimaOf (t : Entry) : List ℕ :=
  [3,4,5,6].filter fun a => decide (Realizable t a)

theorem minimaOf_eq (t : Entry) (ht : t ∈ table) : minimaOf t = t.minima := by
  obtain ⟨_,_,_,_,_,_,_,_,hm⟩ := (verified t ht).fields
  rw [hm]
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, realizes_iff t ht, hm, List.mem_filter]
  exact and_iff_right ha

/-- Each triple records the complete list of applicable minima, the support
sizes in column order and the number of templates in this class. -/
def histogram : List (List ℕ × Row × ℕ) := [
  ([3], (3,3,3), 131), ([3], (3,3,4), 1), ([3], (3,5,5), 4),
  ([4], (3,3,4), 7), ([4], (4,5,5), 5),
  ([5,6], (3,3,3), 21), ([5,6], (3,3,9), 1), ([5,6], (3,4,7), 1),
  ([5,6], (3,5,5), 1), ([5,6], (3,7,7), 1), ([5,6], (5,9,9), 1),
  ([5], (3,3,5), 8), ([5], (3,5,5), 1), ([5], (5,5,5), 7),
  ([6], (6,6,7), 2), ([6], (6,6,8), 1), ([6], (6,6,9), 1),
  ([6], (6,7,7), 10), ([6], (6,7,8), 7), ([6], (6,7,9), 2),
  ([6], (6,8,8), 4), ([6], (6,8,9), 1), ([6], (6,9,9), 1)]

/-- Equality as multisets, so groups absent from the histogram have count zero. -/
theorem support_groups :
    (table.map fun t => (minimaOf t, t.support)).Perm
      (histogram.flatMap fun g => List.replicate g.2.2 (g.1, g.2.1)) := by
  have h : (table.map fun t => (minimaOf t, t.support)) =
      table.map fun t => (t.minima, t.support) := by
    exact List.map_eq_map_iff.mpr fun t ht => by rw [minimaOf_eq t ht]
  rw [h]
  decide +kernel

end
end Hamming.Realize
