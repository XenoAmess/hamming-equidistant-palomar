module
public import Hamming.Automorph.Correct
public import Hamming.Automorph.Entries
public import Hamming.Realize.All

@[expose] public section
namespace Hamming.Automorph

open scoped Classical in
/-- The third field of every catalogue entry is the order of its stabilizer
under simultaneous permutations of the rows and the three columns. -/
theorem table_card : ∀ e ∈ Realize.table, Fintype.card (Stabilizer e.rows) = e.group := by
  intro e he
  exact (card_eq_order (Realize.verified e he).rows.1).trans (table_order e he)

end Hamming.Automorph
