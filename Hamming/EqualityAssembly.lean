module
public import Hamming.EqualityProjection
public import Hamming.EqualitySound
public import Hamming.Bridge.First
public import Hamming.Bridge.LastColumn

@[expose] public section
namespace Hamming.Equality

/-- A complete checked block of normalized rows for one shape. -/
def Block (k : ℕ) (A : Word) (T : List (List Row)) :=
  ∃ (tree : Tree) (codes : List ℕ) (qs : Batch),
    Linked k A tree codes ∧
    choices A = codes.map (decode k) ∧
    tree.all.all (fun U => U.length == k) = true ∧
    tree.all = qs.map Prod.fst ∧
    Checked k A qs ∧ output A qs = T

theorem block {k : ℕ} {A : Word} {T : List (List Row)}
    {tree : Tree} {codes : List ℕ} {qs : Batch}
    (h : Linked k A tree codes)
    (p : choices A = codes.map (decode k))
    (t : tree.all = qs.map Prod.fst)
    (q : Checked k A qs) (o : output A qs = T)
    (w : tree.all.all (fun U => U.length == k) = true) : Block k A T :=
  ⟨tree,codes,qs,h,p,w,t,q,o⟩

def Blocks (k : ℕ) (sources : List Word) (targets : List (List (List Row))) :=
  ∀ A ∈ sources, ∃ T ∈ targets, Block k A T

theorem push {k : ℕ} {A : Word} {T : List (List Row)}
    {sources : List Word} {targets : List (List (List Row))}
    (b : Block k A T) (rest : Blocks k sources targets) :
    Blocks k (A::sources) (T::targets) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ⟨_,List.mem_cons_self ..,b⟩
  · obtain ⟨U,hu,eu⟩ := rest _ h
    exact ⟨_,List.mem_cons_of_mem _ hu,eu⟩

theorem zero (k : ℕ) : Blocks k [] [] := by simp [Blocks]

theorem conclude {k a b c cap : ℕ}
    {sources : List Word} {targets : List (List (List Row))}
    (blocks : Blocks k sources targets)
    (shape : firstCol k cap = sources)
    (S : Finset (Point a b c)) (he : Equalizes S) (hk : S.card = k)
    (pos : 0 < k) (ha : k-4 ≤ a) (hb : k-4 ≤ b) (hc : k-4 ≤ c)
    (bound : a ≤ cap) :
    ∃ L ∈ targets.flatten, Renamed S L ∧ L.Nodup ∧ EqualList a b c L := by
  obtain ⟨A,B,C,la,lb,lc,sh,rg,_,ord,ba,bb,_,src,_,_⟩ :=
    normalize_orbit S he hk pos
  have mem : A ∈ sources := shape ▸ first_mem sh la (fun i hi => (ba i hi).trans_le bound)
  obtain ⟨T,hT,tree,codes,qs,links,allB,width,allU,cert,out⟩ := blocks _ mem
  have hm : B ∈ codes.map (decode k) := by
    rw [← allB]
    exact choices_mem (la.trans lb.symm) rg (Mask.ord ord)
  obtain ⟨U,hu,lu,V,lv,origin⟩ := project links width hm la lb lc ba bb src
  obtain ⟨D,ld,rd,bA,bU,bD,source,nodup,good⟩ :=
    finish he (by omega) (A := A) (B := U) (C := V) (by omega) (by omega) origin
  have matchU : U ∈ qs.map Prod.fst := allU ▸ hu
  have hit := verified cert matchU ha hb hc bA bU bD (ld.trans lv) rd good
  exact ⟨_,List.mem_flatten.mpr ⟨T,hT,out ▸ hit⟩,source,nodup,good⟩

end Hamming.Equality
