module
public import Mathlib.Data.Nat.Choose.Basic
public import Hamming.Basic

@[expose] public section
namespace Hamming.Changes

abbrev Letter := Fin 10 ⊕ Fin 6
abbrev Term := ℕ × Letter × Letter × Letter

def table7 : List Term := [
  (729, Sum.inl 3, Sum.inl 3, Sum.inr 3),
  (729, Sum.inl 3, Sum.inr 3, Sum.inl 3),
  (729, Sum.inr 3, Sum.inl 3, Sum.inl 3),
  (26244, Sum.inl 3, Sum.inr 3, Sum.inr 3),
  (26244, Sum.inr 3, Sum.inl 3, Sum.inr 3),
  (26244, Sum.inr 3, Sum.inr 3, Sum.inl 3),
  (39123, Sum.inr 3, Sum.inr 3, Sum.inr 3),
  (36, Sum.inr 3, Sum.inr 3, Sum.inr 4),
  (36, Sum.inr 3, Sum.inr 4, Sum.inr 3),
  (36, Sum.inr 4, Sum.inr 3, Sum.inr 3),
  (48600, Sum.inr 3, Sum.inl 5, Sum.inl 5),
  (48600, Sum.inl 5, Sum.inr 3, Sum.inl 5),
  (48600, Sum.inl 5, Sum.inl 5, Sum.inr 3)]

def table8 : List Term := [
  (2304, Sum.inl 3, Sum.inl 3, Sum.inr 4),
  (2304, Sum.inl 3, Sum.inr 4, Sum.inl 3),
  (2304, Sum.inr 4, Sum.inl 3, Sum.inl 3),
  (153600, Sum.inr 4, Sum.inl 5, Sum.inl 5),
  (153600, Sum.inl 5, Sum.inr 4, Sum.inl 5),
  (153600, Sum.inl 5, Sum.inl 5, Sum.inr 4)]

def table9 : List Term := [
  (20844, Sum.inl 3, Sum.inl 3, Sum.inl 3),
  (6165, Sum.inl 3, Sum.inl 3, Sum.inr 5),
  (6165, Sum.inl 3, Sum.inr 5, Sum.inl 3),
  (6165, Sum.inr 5, Sum.inl 3, Sum.inl 3),
  (362880, Sum.inl 3, Sum.inl 3, Sum.inl 9),
  (362880, Sum.inl 3, Sum.inl 9, Sum.inl 3),
  (362880, Sum.inl 9, Sum.inl 3, Sum.inl 3),
  (60480, Sum.inl 3, Sum.inl 4, Sum.inl 7),
  (60480, Sum.inl 3, Sum.inl 7, Sum.inl 4),
  (60480, Sum.inl 4, Sum.inl 3, Sum.inl 7),
  (60480, Sum.inl 4, Sum.inl 7, Sum.inl 3),
  (60480, Sum.inl 7, Sum.inl 3, Sum.inl 4),
  (60480, Sum.inl 7, Sum.inl 4, Sum.inl 3),
  (21600, Sum.inl 3, Sum.inl 5, Sum.inl 5),
  (21600, Sum.inl 5, Sum.inl 3, Sum.inl 5),
  (21600, Sum.inl 5, Sum.inl 5, Sum.inl 3),
  (10800, Sum.inl 3, Sum.inr 5, Sum.inr 5),
  (10800, Sum.inr 5, Sum.inl 3, Sum.inr 5),
  (10800, Sum.inr 5, Sum.inr 5, Sum.inl 3),
  (3175200, Sum.inl 3, Sum.inl 7, Sum.inl 7),
  (3175200, Sum.inl 7, Sum.inl 3, Sum.inl 7),
  (3175200, Sum.inl 7, Sum.inl 7, Sum.inl 3),
  (411000, Sum.inl 5, Sum.inl 5, Sum.inr 5),
  (411000, Sum.inl 5, Sum.inr 5, Sum.inl 5),
  (411000, Sum.inr 5, Sum.inl 5, Sum.inl 5),
  (41150592000, Sum.inl 5, Sum.inl 9, Sum.inl 9),
  (41150592000, Sum.inl 9, Sum.inl 5, Sum.inl 9),
  (41150592000, Sum.inl 9, Sum.inl 9, Sum.inl 5),
  (54000, Sum.inr 5, Sum.inr 5, Sum.inr 5),
  (362880000, Sum.inl 6, Sum.inl 6, Sum.inl 7),
  (362880000, Sum.inl 6, Sum.inl 7, Sum.inl 6),
  (362880000, Sum.inl 7, Sum.inl 6, Sum.inl 6),
  (3483648000, Sum.inl 6, Sum.inl 6, Sum.inl 8),
  (3483648000, Sum.inl 6, Sum.inl 8, Sum.inl 6),
  (3483648000, Sum.inl 8, Sum.inl 6, Sum.inl 6),
  (5225472000, Sum.inl 6, Sum.inl 6, Sum.inl 9),
  (5225472000, Sum.inl 6, Sum.inl 9, Sum.inl 6),
  (5225472000, Sum.inl 9, Sum.inl 6, Sum.inl 6),
  (30989952000, Sum.inl 6, Sum.inl 7, Sum.inl 7),
  (30989952000, Sum.inl 7, Sum.inl 6, Sum.inl 7),
  (30989952000, Sum.inl 7, Sum.inl 7, Sum.inl 6),
  (146313216000, Sum.inl 6, Sum.inl 7, Sum.inl 8),
  (146313216000, Sum.inl 6, Sum.inl 8, Sum.inl 7),
  (146313216000, Sum.inl 7, Sum.inl 6, Sum.inl 8),
  (146313216000, Sum.inl 7, Sum.inl 8, Sum.inl 6),
  (146313216000, Sum.inl 8, Sum.inl 6, Sum.inl 7),
  (146313216000, Sum.inl 8, Sum.inl 7, Sum.inl 6),
  (146313216000, Sum.inl 6, Sum.inl 7, Sum.inl 9),
  (146313216000, Sum.inl 6, Sum.inl 9, Sum.inl 7),
  (146313216000, Sum.inl 7, Sum.inl 6, Sum.inl 9),
  (146313216000, Sum.inl 7, Sum.inl 9, Sum.inl 6),
  (146313216000, Sum.inl 9, Sum.inl 6, Sum.inl 7),
  (146313216000, Sum.inl 9, Sum.inl 7, Sum.inl 6),
  (536481792000, Sum.inl 6, Sum.inl 8, Sum.inl 8),
  (536481792000, Sum.inl 8, Sum.inl 6, Sum.inl 8),
  (536481792000, Sum.inl 8, Sum.inl 8, Sum.inl 6),
  (438939648000, Sum.inl 6, Sum.inl 8, Sum.inl 9),
  (438939648000, Sum.inl 6, Sum.inl 9, Sum.inl 8),
  (438939648000, Sum.inl 8, Sum.inl 6, Sum.inl 9),
  (438939648000, Sum.inl 8, Sum.inl 9, Sum.inl 6),
  (438939648000, Sum.inl 9, Sum.inl 6, Sum.inl 8),
  (438939648000, Sum.inl 9, Sum.inl 8, Sum.inl 6),
  (329204736000, Sum.inl 6, Sum.inl 9, Sum.inl 9),
  (329204736000, Sum.inl 9, Sum.inl 6, Sum.inl 9),
  (329204736000, Sum.inl 9, Sum.inl 9, Sum.inl 6)]

def diagonal : List Term := [(25401600, Sum.inl 7, Sum.inl 7, Sum.inl 7)]

def table (m : ℕ) : List Term :=
  if m ≤ 3 then table7 else if m = 4 then table8 else if m ≤ 6 then table9 else diagonal

end Hamming.Changes
