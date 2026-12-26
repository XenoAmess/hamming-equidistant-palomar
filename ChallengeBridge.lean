module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Presentations of minimum equalizers in three-factor Hamming graphs

The three partitions of the rows encode equality in the respective columns.
A presentation chooses a permutation of the columns and assigns actual letters
to the blocks. Its image forgets the order of the rows. The catalogue below
specifies all templates used in the coverage theorem.
-/

namespace Hamming

abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c

variable {a b c : ℕ}
def dist (x y : Point a b c) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)

def Equalizes (S : Finset (Point a b c)) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z

abbrev Row := ℕ × ℕ × ℕ

def D (x y : Row) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)

def Inside (a b c : ℕ) (x : Row) : Prop := x.1 < a ∧ x.2.1 < b ∧ x.2.2 < c

def EqualList (a b c : ℕ) (L : List Row) : Prop :=
  ∀ x y, Inside a b c x → Inside a b c y →
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z

def value (a b c : ℕ) : ℕ :=
  if a = 2 then b*c else if a ≤ 4 then a+4 else if a ≤ 6 then 9 else 7

namespace Flags

def t1 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,0),(2,0,0)]
def t2 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,0),(2,0,1)]
def t3 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,0),(2,1,1)]
def t4 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,1),(2,0,1)]
def t5 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,1),(2,0,2)]
def t6 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,1),(2,1,0)]
def t7 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,1),(2,1,1)]
def t8 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,1),(2,1,2)]
def t9 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,1,1),(2,1,1)]
def t10 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,1,1),(2,1,2)]
def t11 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,1,1),(2,2,2)]
def t12 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(2,0,1)]
def t13 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(2,0,2)]
def t14 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(2,1,0)]
def t15 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(2,1,1)]
def t16 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(2,1,2)]
def t17 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,1),(2,1,0)]
def t18 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,1),(2,1,1)]
def t19 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,1),(2,1,2)]
def t20 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,2),(2,1,0)]
def t21 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,2),(2,1,1)]
def t22 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,2),(2,1,2)]
def t23 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,0),(2,1,0)]
def t24 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,0),(2,1,1)]
def t25 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,0),(2,1,2)]
def t26 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,0),(2,2,0)]
def t27 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,0),(2,2,1)]
def t28 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,0),(2,2,2)]
def t29 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,1),(2,1,1)]
def t30 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,1),(2,1,2)]
def t31 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,1),(2,2,0)]
def t32 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,1),(2,2,2)]
def t33 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,2),(2,1,2)]
def t34 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,1,2),(2,2,2)]
def t35 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,0),(1,1,0),(2,2,1)]
def t36 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,0),(1,1,1),(2,2,0)]
def t37 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,0),(1,1,1),(2,2,1)]
def t38 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,0),(1,1,1),(2,2,2)]
def t39 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,1),(1,1,0),(2,2,0)]
def t40 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,1),(1,1,0),(2,2,1)]
def t41 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,1),(1,1,0),(2,2,2)]
def t42 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,1),(1,1,2),(2,2,0)]
def t43 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,1),(1,1,2),(2,2,2)]
def t44 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,0),(1,2,0),(2,1,1)]
def t45 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,0),(1,2,1),(2,1,0)]
def t46 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,0),(1,2,1),(2,1,1)]
def t47 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,0),(1,2,1),(2,1,2)]
def t48 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,0),(2,1,0)]
def t49 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,0),(2,1,1)]
def t50 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,0),(2,1,2)]
def t51 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,1),(2,1,0)]
def t52 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,1),(2,1,1)]
def t53 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,1),(2,1,2)]
def t54 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,2),(2,1,0)]
def t55 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,2),(2,1,1)]
def t56 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,1,1),(1,2,2),(2,1,2)]
def t57 : List Row := [(0,0,0),(0,0,1),(0,0,2),(1,1,0),(1,2,0),(2,1,1),(2,2,2)]
def t58 : List Row := [(0,0,0),(0,0,1),(0,0,2),(1,1,0),(1,2,1),(2,1,1),(2,2,2)]
def t59 : List Row := [(0,0,0),(0,0,1),(0,0,2),(1,1,3),(1,2,3),(2,1,3),(2,2,3)]
def t60 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,0),(2,0,0)]
def t61 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,0),(2,0,1)]
def t62 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,0),(2,0,2)]
def t63 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,0),(2,1,1)]
def t64 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,0),(2,1,2)]
def t65 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,0),(2,2,2)]
def t66 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,2),(2,0,2)]
def t67 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,2),(2,1,2)]
def t68 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,2),(2,2,0)]
def t69 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,0,2),(2,2,2)]
def t70 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,2),(1,2,2),(2,2,2)]
def t71 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(2,2,2)]
def t72 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,1,2),(2,2,0)]
def t73 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,2),(1,2,0),(2,0,0)]
def t74 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,0),(1,1,1),(2,2,1)]
def t75 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,0),(1,2,2),(2,0,2)]
def t76 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,1),(1,1,1),(2,2,2)]
def t77 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,1),(1,1,2),(2,2,0)]
def t78 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,1),(1,2,1),(2,0,2)]
def t79 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,2),(1,2,1),(2,0,0)]
def t80 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(1,0,2),(1,2,2),(2,0,1)]
def t81 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,0),(1,1,1),(2,1,2)]
def t82 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,1),(1,1,1),(2,1,0)]
def t83 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,1),(1,1,1),(2,2,2)]
def t84 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,1),(1,1,2),(2,0,2)]
def t85 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,1),(1,1,2),(2,1,1)]
def t86 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,1),(1,1,2),(2,2,0)]
def t87 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,2),(1,1,0),(2,0,1)]
def t88 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,2),(1,1,2),(2,0,0)]
def t89 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,2),(1,1,2),(2,1,2)]
def t90 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,0,2),(1,1,2),(2,2,1)]
def t91 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,1,1),(1,1,2),(2,0,0)]
def t92 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,1,1),(1,1,2),(2,1,2)]
def t93 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,1,1),(1,1,2),(2,2,1)]
def t94 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,2,2),(1,1,1),(1,2,2),(2,0,1)]
def t95 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,1,1),(1,1,2),(2,2,1)]
def t96 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,1,1),(1,2,2),(2,1,2)]
def t97 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,1,1),(1,2,2),(2,2,2)]
def t98 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,0),(1,1,1),(2,2,2)]
def t99 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,2),(1,2,0),(2,1,1)]
def t100 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,2),(1,2,0),(2,1,2)]
def t101 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,2),(1,2,0),(2,2,2)]
def t102 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,1,0),(1,1,1),(2,2,2)]
def t103 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,1,0),(1,2,1),(2,1,2)]
def t104 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,1,1),(1,1,2),(2,2,1)]
def t105 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,1,1),(2,2,1),(2,2,2)]
def t106 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,1,2),(1,2,1),(2,2,1)]
def t107 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,1,2),(2,2,0),(2,2,1)]
def t108 : List Row := [(0,0,0),(0,0,1),(0,1,0),(1,1,2),(1,2,1),(1,2,2),(2,1,1)]
def t109 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,0),(1,1,2),(2,2,1)]
def t110 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,1),(1,1,0),(2,1,2)]
def t111 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,1),(1,1,1),(2,1,0)]
def t112 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,1),(1,1,1),(2,2,1)]
def t113 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,2),(1,1,1),(2,0,0)]
def t114 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,2),(1,1,1),(2,1,1)]
def t115 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,2),(1,1,1),(2,2,2)]
def t116 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,2),(1,1,2),(2,0,1)]
def t117 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,0,2),(1,1,2),(2,2,0)]
def t118 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,1,1),(1,1,2),(2,0,2)]
def t119 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,1,1),(1,1,2),(2,2,1)]
def t120 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,0),(1,1,2),(1,2,1),(2,1,2)]
def t121 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,2),(1,0,0),(1,1,0),(2,1,1)]
def t122 : List Row := [(0,0,0),(0,0,1),(0,1,2),(0,2,2),(1,1,0),(1,1,1),(2,2,2)]
def t123 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,0,0),(1,1,2),(1,2,0),(2,2,1)]
def t124 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,0,2),(1,1,0),(1,1,1),(2,2,2)]
def t125 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,0,2),(1,1,2),(2,2,0),(2,2,1)]
def t126 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,1,0),(1,2,1),(1,2,2),(2,1,1)]
def t127 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,1,0),(1,2,2),(2,1,1),(2,2,2)]
def t128 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,1,2),(1,2,0),(1,2,1),(2,1,2)]
def t129 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(1,0,0),(2,0,0)]
def t130 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(1,0,0),(1,4,4),(2,0,0)]
def t131 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,1,2),(1,2,1),(2,0,0)]
def t132 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,1,2),(1,2,1),(2,0,1)]
def t133 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,3,3),(1,4,4),(2,0,0)]
def t134 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,3,3),(2,0,0),(2,4,4)]
def t135 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,1),(1,1,0),(1,2,2),(2,0,0)]
def t136 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,1),(1,1,0),(2,0,2),(2,2,0)]
def t137 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),(1,0,0),(2,0,0)]
def t138 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),(1,0,0),(2,0,1)]
def t139 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),(1,0,1),(2,0,1)]
def t140 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),(1,0,1),(2,0,2)]
def t141 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,1),(1,0,0),(2,0,1)]
def t142 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,1),(1,0,0),(2,0,2)]
def t143 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,1),(1,0,2),(2,0,3)]
def t144 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(1,0,0),(2,0,0),(3,0,0)]
def t145 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(1,0,0),(1,4,4),(2,0,0),(3,0,0)]
def t146 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,3,3),(1,4,4),(2,0,0),(3,0,0)]
def t147 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,3,3),(2,0,0),(2,4,4),(3,0,0)]
def t148 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,0,0),(2,3,3),(3,0,0),(3,4,4)]
def t149 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,0),(1,0,0),(2,0,0)]
def t150 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,0),(1,0,0),(2,0,1)]
def t151 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,0),(1,0,1),(2,0,1)]
def t152 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,0),(1,0,1),(2,0,2)]
def t153 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,1),(1,0,0),(2,0,1)]
def t154 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,1),(1,0,0),(2,0,2)]
def t155 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,0),(0,2,1),(1,0,2),(2,0,3)]
def t156 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(1,1,0),(2,2,0),(3,3,0),(4,4,0)]
def t157 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(1,1,0),(2,2,0),(3,3,0),(4,4,1)]
def t158 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(1,1,0),(2,2,0),(3,3,1),(4,4,1)]
def t159 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(1,1,0),(2,2,0),(3,3,1),(4,4,2)]
def t160 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(1,1,0),(2,2,1),(3,3,2),(4,4,3)]
def t161 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,1,1),(2,0,0)]
def t162 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,1,1),(2,0,1)]
def t163 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,1,1),(2,1,1)]
def t164 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,1),(1,1,0),(2,0,0)]
def t165 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,1),(1,1,0),(2,0,1)]
def t166 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,1),(1,1,0),(2,1,1)]
def t167 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,0),(2,0,0)]
def t168 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,0),(2,0,1)]
def t169 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,0),(2,1,0)]
def t170 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,0),(2,1,1)]
def t171 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,1),(2,0,0)]
def t172 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,1),(2,0,1)]
def t173 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,1),(2,1,0)]
def t174 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,0),(1,1,1),(1,2,1),(2,1,1)]
def t175 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,0),(1,1,1),(2,0,0),(2,2,2)]
def t176 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(1,1,0),(1,1,1),(2,0,1)]
def t177 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,1),(1,0,0),(1,1,0),(1,1,1),(2,1,1)]
def t178 : List Row := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(1,0,0),(1,1,0),(1,1,1),(1,2,1),(2,1,1)]
def t179 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,2),(1,1,1),(1,2,1),(2,1,0)]
def t180 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(0,2,1),(1,0,0),(1,0,1),(1,1,1),(2,1,0)]
def t181 : List Row := [(0,0,0),(0,0,1),(0,1,0),(0,1,2),(0,2,2),(1,0,0),(1,0,2),(1,1,0),(2,0,2)]
def t182 : List Row := [(0,0,0),(0,0,1),(0,1,2),(1,0,2),(1,1,2),(1,2,2),(2,1,2),(2,2,3),(2,2,4)]
def t183 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(1,0,0),(2,0,0),(3,1,1),(4,1,1)]
def t184 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(1,0,0),(1,1,1),(1,2,2),(1,4,4),(2,0,0)]
def t185 : List Row := [(0,0,0),(0,1,1),(0,2,2),(0,3,3),(1,0,0),(1,1,4),(1,2,5),(1,3,6),(2,0,0)]
def t186 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,1,2),(1,2,1),(2,0,0),(2,3,3),(2,4,4)]
def t187 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,0),(1,3,3),(1,4,4),(2,0,0),(2,5,5),(2,6,6)]
def t188 : List Row := [(0,0,0),(0,1,1),(0,2,2),(1,0,3),(1,1,4),(1,2,5),(2,0,6),(2,1,7),(2,2,8)]
def t189 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,0,0),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t190 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,0,1),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t191 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,0,3),(2,3,0),(3,4,4),(4,5,5),(5,6,6)]
def t192 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,0,3),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t193 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,1,1),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t194 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,1,2),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t195 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,1,3),(2,3,1),(3,4,4),(4,5,5),(5,6,6)]
def t196 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,1,3),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t197 : List Row := [(0,0,0),(0,1,1),(1,0,0),(1,2,2),(2,3,3),(2,4,4),(3,5,5),(4,6,6),(5,7,7)]
def t198 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(2,2,2),(2,3,3),(3,2,3),(3,3,2),(4,4,4)]
def t199 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,0,2),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t200 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,0,3),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t201 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,1,0),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t202 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,1,2),(2,2,3),(3,3,4),(4,4,5),(5,5,6)]
def t203 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,1,2),(2,3,3),(3,4,4),(4,5,5),(5,6,6)]
def t204 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,1,3),(2,2,1),(3,3,4),(4,4,5),(5,5,6)]
def t205 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,1,3),(2,2,4),(3,3,5),(4,4,6),(5,5,7)]
def t206 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,1,3),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t207 : List Row := [(0,0,0),(0,1,1),(1,0,1),(1,2,2),(2,3,3),(2,4,4),(3,5,5),(4,6,6),(5,7,7)]
def t208 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,0),(2,1,3),(2,3,1),(3,4,4),(4,5,5),(5,6,6)]
def t209 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,0),(2,1,3),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t210 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,0,4),(2,3,5),(3,4,6),(4,5,7),(5,6,8)]
def t211 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,1,2),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t212 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,1,3),(2,3,4),(3,4,5),(4,5,6),(5,6,7)]
def t213 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,1,4),(2,2,5),(3,3,6),(4,4,7),(5,5,8)]
def t214 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,1,4),(2,3,5),(3,4,6),(4,5,7),(5,6,8)]
def t215 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,3,0),(2,4,4),(3,5,5),(4,6,6),(5,7,7)]
def t216 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,3,1),(2,4,4),(3,5,5),(4,6,6),(5,7,7)]
def t217 : List Row := [(0,0,0),(0,1,1),(1,0,2),(1,2,3),(2,3,4),(2,4,5),(3,5,6),(4,6,7),(5,7,8)]
def t218 : List Row := [(0,0,0),(0,1,1),(1,2,2),(1,3,3),(2,4,4),(2,5,5),(3,6,6),(3,7,7),(4,8,8)]
def t219 : List Row := [(0,0,0),(0,1,1),(1,2,2),(1,3,3),(2,4,4),(2,5,5),(3,6,6),(4,7,7),(5,8,8)]

end Flags

namespace Template
open Flags

abbrev Axis := Row → Row → Bool
def axes : List Axis := [fun x y => x.1 == y.1, fun x y => x.2.1 == y.2.1,
                         fun x y => x.2.2 == y.2.2]

/-- A common row reordering, with the three equality relations permuted.
Alphabet permutations in each column and axis permutations preserve this structure. -/
def Same (L M : List Row) : Prop :=
  ∃ (g : Row → Row) (σ : Axis → Axis), (L.map g).Perm M ∧ (axes.map σ).Perm axes ∧
    ∀ p ∈ axes, ∀ x ∈ L, ∀ y ∈ L, p (g x) (g y) = σ p x y

end Template

namespace Realize

structure Entry where
  rows : List Row
  support : Row
  flags : List ℕ
  minima : List ℕ
  group : ℕ
  deriving DecidableEq

def e1 : Entry := ⟨Flags.t1, (3, 3, 3), [3, 5, 6], [3], 48⟩
def e2 : Entry := ⟨Flags.t2, (3, 3, 3), [3], [3], 2⟩
def e3 : Entry := ⟨Flags.t3, (3, 3, 3), [1], [3], 2⟩
def e4 : Entry := ⟨Flags.t4, (3, 3, 3), [3, 4], [3], 8⟩
def e5 : Entry := ⟨Flags.t5, (3, 3, 3), [3], [3], 4⟩
def e6 : Entry := ⟨Flags.t6, (3, 3, 3), [1], [3], 2⟩
def e7 : Entry := ⟨Flags.t7, (3, 3, 3), [1, 4], [3], 1⟩
def e8 : Entry := ⟨Flags.t8, (3, 3, 3), [1], [3], 1⟩
def e9 : Entry := ⟨Flags.t9, (3, 3, 3), [1, 2, 4], [3], 4⟩
def e10 : Entry := ⟨Flags.t10, (3, 3, 3), [1, 2], [3], 2⟩
def e11 : Entry := ⟨Flags.t11, (3, 3, 3), [1], [3], 4⟩
def e12 : Entry := ⟨Flags.t12, (3, 3, 3), [3], [3], 4⟩
def e13 : Entry := ⟨Flags.t13, (3, 3, 3), [3], [3], 2⟩
def e14 : Entry := ⟨Flags.t14, (3, 3, 3), [1], [3], 1⟩
def e15 : Entry := ⟨Flags.t15, (3, 3, 3), [1], [3], 1⟩
def e16 : Entry := ⟨Flags.t16, (3, 3, 3), [1], [3], 1⟩
def e17 : Entry := ⟨Flags.t17, (3, 3, 3), [1], [3], 1⟩
def e18 : Entry := ⟨Flags.t18, (3, 3, 3), [1], [3], 1⟩
def e19 : Entry := ⟨Flags.t19, (3, 3, 3), [1], [3], 1⟩
def e20 : Entry := ⟨Flags.t20, (3, 3, 3), [1], [3], 1⟩
def e21 : Entry := ⟨Flags.t21, (3, 3, 3), [1], [3], 1⟩
def e22 : Entry := ⟨Flags.t22, (3, 3, 3), [1], [3], 1⟩
def e23 : Entry := ⟨Flags.t23, (3, 3, 3), [1, 2], [3], 2⟩
def e24 : Entry := ⟨Flags.t24, (3, 3, 3), [1, 2], [3], 1⟩
def e25 : Entry := ⟨Flags.t25, (3, 3, 3), [1, 2], [3], 1⟩
def e26 : Entry := ⟨Flags.t26, (3, 3, 3), [1], [3], 1⟩
def e27 : Entry := ⟨Flags.t27, (3, 3, 3), [1], [3], 2⟩
def e28 : Entry := ⟨Flags.t28, (3, 3, 3), [1], [3], 1⟩
def e29 : Entry := ⟨Flags.t29, (3, 3, 3), [1, 2], [3], 2⟩
def e30 : Entry := ⟨Flags.t30, (3, 3, 3), [1, 2], [3], 1⟩
def e31 : Entry := ⟨Flags.t31, (3, 3, 3), [1], [3], 2⟩
def e32 : Entry := ⟨Flags.t32, (3, 3, 3), [1], [3], 1⟩
def e33 : Entry := ⟨Flags.t33, (3, 3, 3), [1, 2], [3], 2⟩
def e34 : Entry := ⟨Flags.t34, (3, 3, 3), [1], [3], 2⟩
def e35 : Entry := ⟨Flags.t35, (3, 3, 3), [0], [3], 2⟩
def e36 : Entry := ⟨Flags.t36, (3, 3, 3), [0], [3], 2⟩
def e37 : Entry := ⟨Flags.t37, (3, 3, 3), [4], [3], 2⟩
def e38 : Entry := ⟨Flags.t38, (3, 3, 3), [0], [3], 2⟩
def e39 : Entry := ⟨Flags.t39, (3, 3, 3), [0], [3], 1⟩
def e40 : Entry := ⟨Flags.t40, (3, 3, 3), [0], [3], 1⟩
def e41 : Entry := ⟨Flags.t41, (3, 3, 3), [0], [3], 1⟩
def e42 : Entry := ⟨Flags.t42, (3, 3, 3), [0], [3], 1⟩
def e43 : Entry := ⟨Flags.t43, (3, 3, 3), [0], [3], 2⟩
def e44 : Entry := ⟨Flags.t44, (3, 3, 3), [2], [3], 1⟩
def e45 : Entry := ⟨Flags.t45, (3, 3, 3), [2], [3], 2⟩
def e46 : Entry := ⟨Flags.t46, (3, 3, 3), [2, 4], [3], 1⟩
def e47 : Entry := ⟨Flags.t47, (3, 3, 3), [2], [3], 1⟩
def e48 : Entry := ⟨Flags.t48, (3, 3, 3), [2], [3], 1⟩
def e49 : Entry := ⟨Flags.t49, (3, 3, 3), [2], [3], 1⟩
def e50 : Entry := ⟨Flags.t50, (3, 3, 3), [2], [3], 1⟩
def e51 : Entry := ⟨Flags.t51, (3, 3, 3), [2], [3], 1⟩
def e52 : Entry := ⟨Flags.t52, (3, 3, 3), [2], [3], 1⟩
def e53 : Entry := ⟨Flags.t53, (3, 3, 3), [2], [3], 1⟩
def e54 : Entry := ⟨Flags.t54, (3, 3, 3), [2], [3], 1⟩
def e55 : Entry := ⟨Flags.t55, (3, 3, 3), [2], [3], 1⟩
def e56 : Entry := ⟨Flags.t56, (3, 3, 3), [2], [3], 1⟩
def e57 : Entry := ⟨Flags.t57, (3, 3, 3), [0], [3], 2⟩
def e58 : Entry := ⟨Flags.t58, (3, 3, 3), [0], [3], 4⟩
def e59 : Entry := ⟨Flags.t59, (3, 3, 4), [0], [3], 48⟩
def e60 : Entry := ⟨Flags.t60, (3, 3, 3), [1], [3], 4⟩
def e61 : Entry := ⟨Flags.t61, (3, 3, 3), [1], [3], 2⟩
def e62 : Entry := ⟨Flags.t62, (3, 3, 3), [1], [3], 1⟩
def e63 : Entry := ⟨Flags.t63, (3, 3, 3), [1], [3], 4⟩
def e64 : Entry := ⟨Flags.t64, (3, 3, 3), [1], [3], 1⟩
def e65 : Entry := ⟨Flags.t65, (3, 3, 3), [1], [3], 2⟩
def e66 : Entry := ⟨Flags.t66, (3, 3, 3), [1], [3], 4⟩
def e67 : Entry := ⟨Flags.t67, (3, 3, 3), [1], [3], 4⟩
def e68 : Entry := ⟨Flags.t68, (3, 3, 3), [1], [3], 2⟩
def e69 : Entry := ⟨Flags.t69, (3, 3, 3), [1], [3], 2⟩
def e70 : Entry := ⟨Flags.t70, (3, 3, 3), [1], [3], 16⟩
def e71 : Entry := ⟨Flags.t71, (3, 3, 3), [0], [3], 4⟩
def e72 : Entry := ⟨Flags.t72, (3, 3, 3), [0], [3], 1⟩
def e73 : Entry := ⟨Flags.t73, (3, 3, 3), [0], [3], 2⟩
def e74 : Entry := ⟨Flags.t74, (3, 3, 3), [4], [3], 1⟩
def e75 : Entry := ⟨Flags.t75, (3, 3, 3), [4], [3], 1⟩
def e76 : Entry := ⟨Flags.t76, (3, 3, 3), [0], [3], 1⟩
def e77 : Entry := ⟨Flags.t77, (3, 3, 3), [0], [3], 2⟩
def e78 : Entry := ⟨Flags.t78, (3, 3, 3), [0], [3], 1⟩
def e79 : Entry := ⟨Flags.t79, (3, 3, 3), [0], [3], 1⟩
def e80 : Entry := ⟨Flags.t80, (3, 3, 3), [0], [3], 1⟩
def e81 : Entry := ⟨Flags.t81, (3, 3, 3), [2], [3], 1⟩
def e82 : Entry := ⟨Flags.t82, (3, 3, 3), [0], [3], 1⟩
def e83 : Entry := ⟨Flags.t83, (3, 3, 3), [0], [3], 1⟩
def e84 : Entry := ⟨Flags.t84, (3, 3, 3), [0], [3], 2⟩
def e85 : Entry := ⟨Flags.t85, (3, 3, 3), [2], [3], 1⟩
def e86 : Entry := ⟨Flags.t86, (3, 3, 3), [0], [3], 1⟩
def e87 : Entry := ⟨Flags.t87, (3, 3, 3), [0], [3], 1⟩
def e88 : Entry := ⟨Flags.t88, (3, 3, 3), [0], [3], 1⟩
def e89 : Entry := ⟨Flags.t89, (3, 3, 3), [0], [3], 2⟩
def e90 : Entry := ⟨Flags.t90, (3, 3, 3), [0], [3], 1⟩
def e91 : Entry := ⟨Flags.t91, (3, 3, 3), [0], [3], 1⟩
def e92 : Entry := ⟨Flags.t92, (3, 3, 3), [0], [3], 1⟩
def e93 : Entry := ⟨Flags.t93, (3, 3, 3), [0], [3], 1⟩
def e94 : Entry := ⟨Flags.t94, (3, 3, 3), [0], [3], 1⟩
def e95 : Entry := ⟨Flags.t95, (3, 3, 3), [4], [3], 2⟩
def e96 : Entry := ⟨Flags.t96, (3, 3, 3), [1, 2], [3], 2⟩
def e97 : Entry := ⟨Flags.t97, (3, 3, 3), [1], [3], 2⟩
def e98 : Entry := ⟨Flags.t98, (3, 3, 3), [0], [3], 12⟩
def e99 : Entry := ⟨Flags.t99, (3, 3, 3), [1, 2], [3], 2⟩
def e100 : Entry := ⟨Flags.t100, (3, 3, 3), [1], [3], 1⟩
def e101 : Entry := ⟨Flags.t101, (3, 3, 3), [1], [3], 1⟩
def e102 : Entry := ⟨Flags.t102, (3, 3, 3), [0], [3], 2⟩
def e103 : Entry := ⟨Flags.t103, (3, 3, 3), [1], [3], 1⟩
def e104 : Entry := ⟨Flags.t104, (3, 3, 3), [0], [3], 2⟩
def e105 : Entry := ⟨Flags.t105, (3, 3, 3), [0], [3], 1⟩
def e106 : Entry := ⟨Flags.t106, (3, 3, 3), [0], [3], 1⟩
def e107 : Entry := ⟨Flags.t107, (3, 3, 3), [0], [3], 2⟩
def e108 : Entry := ⟨Flags.t108, (3, 3, 3), [0], [3], 4⟩
def e109 : Entry := ⟨Flags.t109, (3, 3, 3), [0], [3], 2⟩
def e110 : Entry := ⟨Flags.t110, (3, 3, 3), [0], [3], 1⟩
def e111 : Entry := ⟨Flags.t111, (3, 3, 3), [2], [3], 1⟩
def e112 : Entry := ⟨Flags.t112, (3, 3, 3), [0], [3], 2⟩
def e113 : Entry := ⟨Flags.t113, (3, 3, 3), [0], [3], 2⟩
def e114 : Entry := ⟨Flags.t114, (3, 3, 3), [0], [3], 1⟩
def e115 : Entry := ⟨Flags.t115, (3, 3, 3), [0], [3], 1⟩
def e116 : Entry := ⟨Flags.t116, (3, 3, 3), [0], [3], 2⟩
def e117 : Entry := ⟨Flags.t117, (3, 3, 3), [0], [3], 1⟩
def e118 : Entry := ⟨Flags.t118, (3, 3, 3), [0], [3], 1⟩
def e119 : Entry := ⟨Flags.t119, (3, 3, 3), [0], [3], 1⟩
def e120 : Entry := ⟨Flags.t120, (3, 3, 3), [0], [3], 2⟩
def e121 : Entry := ⟨Flags.t121, (3, 3, 3), [2], [3], 1⟩
def e122 : Entry := ⟨Flags.t122, (3, 3, 3), [0], [3], 2⟩
def e123 : Entry := ⟨Flags.t123, (3, 3, 3), [0], [3], 2⟩
def e124 : Entry := ⟨Flags.t124, (3, 3, 3), [0], [3], 8⟩
def e125 : Entry := ⟨Flags.t125, (3, 3, 3), [0], [3], 4⟩
def e126 : Entry := ⟨Flags.t126, (3, 3, 3), [0], [3], 2⟩
def e127 : Entry := ⟨Flags.t127, (3, 3, 3), [0], [3], 4⟩
def e128 : Entry := ⟨Flags.t128, (3, 3, 3), [0], [3], 4⟩
def e129 : Entry := ⟨Flags.t129, (3, 5, 5), [6], [3], 96⟩
def e130 : Entry := ⟨Flags.t130, (3, 5, 5), [6], [3], 12⟩
def e131 : Entry := ⟨Flags.t131, (3, 3, 3), [1], [3], 8⟩
def e132 : Entry := ⟨Flags.t132, (3, 3, 3), [1], [3], 2⟩
def e133 : Entry := ⟨Flags.t133, (3, 5, 5), [6], [3], 16⟩
def e134 : Entry := ⟨Flags.t134, (3, 5, 5), [6], [3], 8⟩
def e135 : Entry := ⟨Flags.t135, (3, 3, 3), [1], [3], 2⟩
def e136 : Entry := ⟨Flags.t136, (3, 3, 3), [0], [3], 12⟩
def e137 : Entry := ⟨Flags.t137, (3, 3, 4), [3, 5, 6], [4], 48⟩
def e138 : Entry := ⟨Flags.t138, (3, 3, 4), [3], [4], 4⟩
def e139 : Entry := ⟨Flags.t139, (3, 3, 4), [3, 4], [4], 16⟩
def e140 : Entry := ⟨Flags.t140, (3, 3, 4), [3], [4], 4⟩
def e141 : Entry := ⟨Flags.t141, (3, 3, 4), [3], [4], 8⟩
def e142 : Entry := ⟨Flags.t142, (3, 3, 4), [3], [4], 2⟩
def e143 : Entry := ⟨Flags.t143, (3, 3, 4), [3], [4], 8⟩
def e144 : Entry := ⟨Flags.t144, (4, 5, 5), [6], [4], 288⟩
def e145 : Entry := ⟨Flags.t145, (4, 5, 5), [6], [4], 24⟩
def e146 : Entry := ⟨Flags.t146, (4, 5, 5), [6], [4], 32⟩
def e147 : Entry := ⟨Flags.t147, (4, 5, 5), [6], [4], 8⟩
def e148 : Entry := ⟨Flags.t148, (4, 5, 5), [6], [4], 48⟩
def e149 : Entry := ⟨Flags.t149, (3, 3, 5), [3, 5, 6], [5], 192⟩
def e150 : Entry := ⟨Flags.t150, (3, 3, 5), [3], [5], 12⟩
def e151 : Entry := ⟨Flags.t151, (3, 3, 5), [3, 4], [5], 48⟩
def e152 : Entry := ⟨Flags.t152, (3, 3, 5), [3], [5], 8⟩
def e153 : Entry := ⟨Flags.t153, (3, 3, 5), [3], [5], 24⟩
def e154 : Entry := ⟨Flags.t154, (3, 3, 5), [3], [5], 4⟩
def e155 : Entry := ⟨Flags.t155, (3, 3, 5), [3], [5], 8⟩
def e156 : Entry := ⟨Flags.t156, (5, 5, 5), [3], [5], 1152⟩
def e157 : Entry := ⟨Flags.t157, (5, 5, 5), [3], [5], 72⟩
def e158 : Entry := ⟨Flags.t158, (5, 5, 5), [3], [5], 96⟩
def e159 : Entry := ⟨Flags.t159, (5, 5, 5), [3], [5], 16⟩
def e160 : Entry := ⟨Flags.t160, (5, 5, 5), [3], [5], 48⟩
def e161 : Entry := ⟨Flags.t161, (3, 3, 3), [7], [5, 6], 2⟩
def e162 : Entry := ⟨Flags.t162, (3, 3, 3), [7], [5, 6], 1⟩
def e163 : Entry := ⟨Flags.t163, (3, 3, 3), [7], [5, 6], 2⟩
def e164 : Entry := ⟨Flags.t164, (3, 3, 3), [7], [5, 6], 2⟩
def e165 : Entry := ⟨Flags.t165, (3, 3, 3), [7], [5, 6], 1⟩
def e166 : Entry := ⟨Flags.t166, (3, 3, 3), [7], [5, 6], 2⟩
def e167 : Entry := ⟨Flags.t167, (3, 3, 3), [7], [5, 6], 1⟩
def e168 : Entry := ⟨Flags.t168, (3, 3, 3), [7], [5, 6], 1⟩
def e169 : Entry := ⟨Flags.t169, (3, 3, 3), [7], [5, 6], 1⟩
def e170 : Entry := ⟨Flags.t170, (3, 3, 3), [7], [5, 6], 1⟩
def e171 : Entry := ⟨Flags.t171, (3, 3, 3), [7], [5, 6], 1⟩
def e172 : Entry := ⟨Flags.t172, (3, 3, 3), [7], [5, 6], 1⟩
def e173 : Entry := ⟨Flags.t173, (3, 3, 3), [7], [5, 6], 1⟩
def e174 : Entry := ⟨Flags.t174, (3, 3, 3), [7], [5, 6], 1⟩
def e175 : Entry := ⟨Flags.t175, (3, 3, 3), [7], [5, 6], 12⟩
def e176 : Entry := ⟨Flags.t176, (3, 3, 3), [7], [5, 6], 2⟩
def e177 : Entry := ⟨Flags.t177, (3, 3, 3), [7], [5, 6], 1⟩
def e178 : Entry := ⟨Flags.t178, (3, 3, 3), [7], [5, 6], 2⟩
def e179 : Entry := ⟨Flags.t179, (3, 3, 3), [7], [5, 6], 2⟩
def e180 : Entry := ⟨Flags.t180, (3, 3, 3), [7], [5, 6], 1⟩
def e181 : Entry := ⟨Flags.t181, (3, 3, 3), [7], [5, 6], 2⟩
def e182 : Entry := ⟨Flags.t182, (3, 3, 5), [3, 5, 6], [5], 16⟩
def e183 : Entry := ⟨Flags.t183, (5, 5, 5), [6], [5], 96⟩
def e184 : Entry := ⟨Flags.t184, (3, 5, 5), [7], [5, 6], 8⟩
def e185 : Entry := ⟨Flags.t185, (3, 4, 7), [7], [5, 6], 12⟩
def e186 : Entry := ⟨Flags.t186, (3, 5, 5), [1, 6], [5], 16⟩
def e187 : Entry := ⟨Flags.t187, (3, 7, 7), [7], [5, 6], 96⟩
def e188 : Entry := ⟨Flags.t188, (3, 3, 9), [7], [5, 6], 72⟩
def e189 : Entry := ⟨Flags.t189, (6, 7, 7), [7], [6], 72⟩
def e190 : Entry := ⟨Flags.t190, (6, 7, 7), [7], [6], 6⟩
def e191 : Entry := ⟨Flags.t191, (6, 7, 7), [7], [6], 24⟩
def e192 : Entry := ⟨Flags.t192, (6, 7, 8), [7], [6], 12⟩
def e193 : Entry := ⟨Flags.t193, (6, 7, 7), [7], [6], 24⟩
def e194 : Entry := ⟨Flags.t194, (6, 7, 7), [7], [6], 12⟩
def e195 : Entry := ⟨Flags.t195, (6, 7, 7), [7], [6], 12⟩
def e196 : Entry := ⟨Flags.t196, (6, 7, 8), [7], [6], 6⟩
def e197 : Entry := ⟨Flags.t197, (6, 8, 8), [7], [6], 48⟩
def e198 : Entry := ⟨Flags.t198, (5, 5, 5), [0], [5], 192⟩
def e199 : Entry := ⟨Flags.t199, (6, 7, 7), [7], [6], 6⟩
def e200 : Entry := ⟨Flags.t200, (6, 7, 8), [7], [6], 6⟩
def e201 : Entry := ⟨Flags.t201, (6, 7, 7), [7], [6], 24⟩
def e202 : Entry := ⟨Flags.t202, (6, 6, 7), [7], [6], 24⟩
def e203 : Entry := ⟨Flags.t203, (6, 7, 7), [7], [6], 6⟩
def e204 : Entry := ⟨Flags.t204, (6, 6, 7), [7], [6], 36⟩
def e205 : Entry := ⟨Flags.t205, (6, 6, 8), [7], [6], 12⟩
def e206 : Entry := ⟨Flags.t206, (6, 7, 8), [7], [6], 6⟩
def e207 : Entry := ⟨Flags.t207, (6, 8, 8), [7], [6], 24⟩
def e208 : Entry := ⟨Flags.t208, (6, 7, 7), [7], [6], 24⟩
def e209 : Entry := ⟨Flags.t209, (6, 7, 8), [7], [6], 6⟩
def e210 : Entry := ⟨Flags.t210, (6, 7, 9), [7], [6], 36⟩
def e211 : Entry := ⟨Flags.t211, (6, 7, 8), [7], [6], 12⟩
def e212 : Entry := ⟨Flags.t212, (6, 7, 8), [7], [6], 6⟩
def e213 : Entry := ⟨Flags.t213, (6, 6, 9), [7], [6], 72⟩
def e214 : Entry := ⟨Flags.t214, (6, 7, 9), [7], [6], 12⟩
def e215 : Entry := ⟨Flags.t215, (6, 8, 8), [7], [6], 12⟩
def e216 : Entry := ⟨Flags.t216, (6, 8, 8), [7], [6], 12⟩
def e217 : Entry := ⟨Flags.t217, (6, 8, 9), [7], [6], 24⟩
def e218 : Entry := ⟨Flags.t218, (5, 9, 9), [7], [5, 6], 768⟩
def e219 : Entry := ⟨Flags.t219, (6, 9, 9), [7], [6], 576⟩

def table : List Entry := [
  e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
  e11, e12, e13, e14, e15, e16, e17, e18, e19, e20,
  e21, e22, e23, e24, e25, e26, e27, e28, e29, e30,
  e31, e32, e33, e34, e35, e36, e37, e38, e39, e40,
  e41, e42, e43, e44, e45, e46, e47, e48, e49, e50,
  e51, e52, e53, e54, e55, e56, e57, e58, e59, e60,
  e61, e62, e63, e64, e65, e66, e67, e68, e69, e70,
  e71, e72, e73, e74, e75, e76, e77, e78, e79, e80,
  e81, e82, e83, e84, e85, e86, e87, e88, e89, e90,
  e91, e92, e93, e94, e95, e96, e97, e98, e99, e100,
  e101, e102, e103, e104, e105, e106, e107, e108, e109, e110,
  e111, e112, e113, e114, e115, e116, e117, e118, e119, e120,
  e121, e122, e123, e124, e125, e126, e127, e128, e129, e130,
  e131, e132, e133, e134, e135, e136, e137, e138, e139, e140,
  e141, e142, e143, e144, e145, e146, e147, e148, e149, e150,
  e151, e152, e153, e154, e155, e156, e157, e158, e159, e160,
  e161, e162, e163, e164, e165, e166, e167, e168, e169, e170,
  e171, e172, e173, e174, e175, e176, e177, e178, e179, e180,
  e181, e182, e183, e184, e185, e186, e187, e188, e189, e190,
  e191, e192, e193, e194, e195, e196, e197, e198, e199, e200,
  e201, e202, e203, e204, e205, e206, e207, e208, e209, e210,
  e211, e212, e213, e214, e215, e216, e217, e218, e219]

def mask (x y z : Bool) : ℕ := x.toNat + 2*y.toNat + 4*z.toNat

def accepts (t : Entry) (m : ℕ) : Bool :=
  t.flags.any fun f => (m &&& f) == m

def fit (t : Entry) (x y z : ℕ) : Bool :=
  accepts t (mask (decide (t.support.1 < x)) (decide (t.support.2.1 < y))
    (decide (t.support.2.2 < z)))

def eligible (t : Entry) (a : ℕ) : Bool :=
  decide (t.rows.length = value a a a ∧ t.support.1 ≤ a) &&
    fit t (max a t.support.1) (max a t.support.2.1) (max a t.support.2.2)

/-- The three columns contain every letter of their indicated initial intervals. -/
abbrev Full (t : Entry) : Prop :=
  (∀ i ∈ List.range t.support.1, ∃ r ∈ t.rows, r.1 = i) ∧
  (∀ i ∈ List.range t.support.2.1, ∃ r ∈ t.rows, r.2.1 = i) ∧
  (∀ i ∈ List.range t.support.2.2, ∃ r ∈ t.rows, r.2.2 = i)

/-- The stored codes form the antichain of maximal accepted flags. -/
abbrev Maximal (t : Entry) : Prop :=
  t.flags.Nodup ∧ (∀ f ∈ t.flags, f < 8) ∧
    ∀ m ∈ List.range 8, m ∈ t.flags ↔ (accepts t m = true ∧
      ∀ p ∈ List.range 8, accepts t p = true → (m &&& p) = m → p = m)

abbrev Metadata (t : Entry) : Prop :=
  t.rows ≠ [] ∧ 7 ≤ t.rows.length ∧ t.rows.length ≤ 9 ∧
  t.support.1 ≤ t.support.2.1 ∧ t.support.2.1 ≤ t.support.2.2 ∧
  Full t ∧ Maximal t ∧ t.minima ≠ [] ∧ t.minima = [3,4,5,6].filter (eligible t)

def test (t : Entry) (x y z : Bool) : Prop :=
  let p := EqualList (t.support.1+x.toNat) (t.support.2.1+y.toNat)
    (t.support.2.2+z.toNat) t.rows
  if accepts t (mask x y z) then p else ¬p

structure Valid (t : Entry) : Prop where
  rows : t.rows.Nodup ∧ ∀ r ∈ t.rows, Inside t.support.1 t.support.2.1 t.support.2.2 r
  fields : Metadata t
  checked : ∀ x y z, test t x y z

end Realize

namespace Automorph

noncomputable instance permFintype (n : ℕ) : Fintype (Equiv.Perm (Fin n)) :=
  Fintype.ofInjective (fun g => ⇑g) (fun _ _ h => Equiv.ext (congrFun h))

abbrev Axis := Fin 3

def get (x : Row) (i : Axis) : ℕ :=
  if i.val = 0 then x.1 else if i.val = 1 then x.2.1 else x.2.2

def Preserves (L : List Row) (p : Equiv.Perm Axis × Equiv.Perm (Fin L.length)) : Prop :=
  ∀ (i j : Fin L.length) (k : Axis),
    get (L.get i) (p.1 k) = get (L.get j) (p.1 k) ↔
      get (L.get (p.2 i)) k = get (L.get (p.2 j)) k

abbrev Stabilizer (L : List Row) :=
  {p : Equiv.Perm Axis × Equiv.Perm (Fin L.length) // Preserves L p}

end Automorph

namespace Formula

def orders (n : Row) (σ : Equiv.Perm (Fin 3)) : Row :=
  (Automorph.get n (σ.symm 0), Automorph.get n (σ.symm 1), Automorph.get n (σ.symm 2))

def countAt (t : Realize.Entry) (u v : Row) : ℕ :=
  if Realize.fit t v.1 v.2.1 v.2.2 then
    u.1.descFactorial t.support.1 * u.2.1.descFactorial t.support.2.1 *
      u.2.2.descFactorial t.support.2.2
  else 0

end Formula

namespace Orbit
open Hamming.Automorph
open scoped Classical
noncomputable section

abbrev Pt (n : Row) := Point n.1 n.2.1 n.2.2
def encode {n : Row} (p : Pt n) : Row := (p.1.val, p.2.1.val, p.2.2.val)

def Respects (L : List Row) (n : Row) (σ : Equiv.Perm Axis) (f : Fin L.length → Pt n) : Prop :=
  ∀ (i j : Fin L.length) (k : Axis),
    get (encode (n:=n) (f i)) k = get (encode (n:=n) (f j)) k ↔
    get (L.get i) (σ k) = get (L.get j) (σ k)

abbrev Presented (L : List Row) (n : Row) (σ : Equiv.Perm Axis) :=
  {f // Respects L n σ f}

abbrev Presentation (L : List Row) (n : Row) :=
  Σ σ, Presented L n σ

def image {L : List Row} {n : Row} (p : Presentation L n) : Finset (Pt n) :=
  Finset.univ.image p.2.val

def Survives {n : Row} (m : Row) (S : Finset (Pt n)) : Prop :=
  ∀ x y, Inside m.1 m.2.1 m.2.2 x → Inside m.1 m.2.1 m.2.2 y →
    ∃ z ∈ S, x = encode (n:=n) z ∨ y = encode (n:=n) z ∨
      D x (encode (n:=n) z) = D y (encode (n:=n) z)

variable {n : Row} {L M : List Row}

-- §5 A vertex occurs in the image exactly when some template row carries it.
theorem mem_image (p : Presentation L n) (x : Pt n) :
    x ∈ image p ↔ ∃ i, p.2.val i = x := by sorry

-- §5 Distinct template rows give distinct vertices.
theorem row_inj (p : Presentation L n) (hL : L.Nodup) : Function.Injective p.2.val := by sorry

-- §5 For a template without repeated rows, the image has the prescribed size.
theorem image_card (p : Presentation L n) (hL : L.Nodup) :
    (image p).card = L.length := by sorry

-- §5 Equal images determine a bijection of the two sets of row indices.
theorem matching (p : Presentation L n) (q : Presentation M n) (hL : L.Nodup) (hM : M.Nodup)
    (eq : image p = image q) :
    ∃ τ : Fin L.length ≃ Fin M.length, ∀ i, p.2.val i = q.2.val (τ i) := by sorry

def act (p : Presentation L n) (γ : Stabilizer L) : Presentation L n :=
  ⟨p.1.trans γ.val.1, ⟨p.2.val ∘ γ.val.2, fun i j k =>
    (p.2.property (γ.val.2 i) (γ.val.2 j) k).trans (γ.property i j (p.1 k)).symm⟩⟩

-- §5 The stabilizer action preserves the unordered image.
theorem image_act (p : Presentation L n) (γ : Stabilizer L) :
    image (act p γ) = image p := by sorry

-- §5 The stabilizer acts freely on presentations of a template with distinct rows.
theorem act_injective (p : Presentation L n) (hL : L.Nodup) :
    Function.Injective (act p) := by sorry

-- §5 The orientation and the assigned vertices determine a presentation.
theorem presentation_ext {p q : Presentation L n}
    (hσ : p.1 = q.1) (hr : ∀ i, p.2.val i = q.2.val i) : p = q := by sorry

-- §5 The stabilizer acts transitively on the presentations with a given image.
theorem act_transitive (p q : Presentation L n) (hL : L.Nodup) (eq : image q = image p) :
    ∃ γ, act p γ = q := by sorry

-- §5 Every nonempty fibre has the size of the stabilizer.
theorem fiber_count (p : Presentation L n) (hL : L.Nodup) :
    Fintype.card {q : Presentation L n // image q = image p} = Fintype.card (Stabilizer L) := by sorry

-- §5 Any condition on images gives the same stabilizer factor in the presentation count.
theorem orbit_count (L : List Row) (n : Row) (P : Finset (Pt n) → Prop) (hL : L.Nodup) :
    Fintype.card {p : Presentation L n // P (image p)} =
      Fintype.card {S : Finset (Pt n) // P S ∧ ∃ p : Presentation L n, image p = S} *
        Fintype.card (Stabilizer L) := by sorry

-- §5 Inequivalent templates cannot give the same labelled set.
theorem same_of_image_eq (p : Presentation L n) (q : Presentation M n)
    (hL : L.Nodup) (hM : M.Nodup) (eq : image p = image q) : Template.Same L M := by sorry

end
end Orbit

namespace Bridge

-- §5 Every minimum equalizer with shortest side from three to six has a listed presentation.
theorem complete {a b c : ℕ} (S : Finset (Point a b c))
    (ha : 3 ≤ min (min a b) c) (ha' : min (min a b) c ≤ 6)
    (he : Equalizes S)
    (hk : S.card = value (min (min a b) c) (min (min a b) c) (min (min a b) c)) :
    ∃ e ∈ Realize.table, ∃ p : Orbit.Presentation e.rows (a,b,c),
      Orbit.image p = S ∧
      e.rows.length = value (min (min a b) c) (min (min a b) c) (min (min a b) c) := by sorry

end Bridge

namespace Embedding
open scoped Classical
noncomputable section

variable {ι : Type} {s n m : ℕ} {f : ι → ℕ}

abbrev Assignment (n : ℕ) (f : ι → ℕ) :=
  {g : ι → Fin n // ∀ i j, g i = g j ↔ f i = f j}

structure Covers (f : ι → ℕ) (s : ℕ) : Prop where
  bound : ∀ i, f i < s
  full : ∀ a : Fin s, ∃ i, f i = a.val

def Covers.letter (h : Covers f s) (i : ι) : Fin s := ⟨f i, h.bound i⟩

def Covers.assign (h : Covers f s) (e : Fin s ↪ Fin n) : Assignment n f :=
  ⟨fun i => e (h.letter i), fun _ _ => e.injective.eq_iff.trans Fin.val_inj.symm⟩

-- §5 Injections of the occupied letters correspond bijectively to assignments preserving equality.
theorem Covers.bijective (h : Covers f s) (n : ℕ) :
    Function.Bijective (h.assign (n:=n)) := by sorry

-- §5 The number of assignments is a falling factorial, also when the support is too large.
theorem Covers.card (h : Covers f s) (n : ℕ) [Fintype (Assignment n f)] :
    Fintype.card (Assignment n f) = n.descFactorial s := by sorry

-- §5 An assignment extends to a permutation preserving any larger alphabet.
theorem Covers.relabel (h : Covers f s) (g : Assignment n f) (hn : n ≤ m) :
    s ≤ m ∧ ∃ e : Equiv.Perm ℕ, (∀ x, e x < m ↔ x < m) ∧
      ∀ i, e (f i) = (g.val i).val := by sorry

end
end Embedding

namespace Embedding
open Hamming.Automorph Hamming.Orbit Hamming.Realize Hamming.Formula
open scoped Classical
noncomputable section

variable {t : Entry}

-- §5 There are three possible coordinate indices.
theorem axis_cases (k : Axis) : k = 0 ∨ k = 1 ∨ k = 2 := by sorry

-- §5 Each orientation uses each coordinate exactly once.
theorem axis_perm (σ : Equiv.Perm Axis) :
    List.Perm [σ 0, σ 1, σ 2] [(0 : Axis), 1, 2] := by sorry

-- §5 Each coordinate in template order is read from the inverse orientation.
theorem get_orders (n : Row) (σ : Equiv.Perm Axis) (k : Axis) :
    get (orders n σ) k = get n (σ.symm k) := by sorry

-- §5 The inverse orientation restores the original box.
theorem orders_inv (n : Row) (σ : Equiv.Perm Axis) : orders (orders n σ) σ.symm = n := by sorry

-- §5 Permuting the coordinates preserves Hamming distance.
theorem D_orders (x y : Row) (σ : Equiv.Perm Axis) :
    D (orders x σ) (orders y σ) = D x y := by sorry

-- §5 Membership in a box is equivalent to the three coordinate bounds.
theorem inside_axes (x n : Row) :
    Inside n.1 n.2.1 n.2.2 x ↔ ∀ k, get x k < get n k := by sorry

-- §5 Simultaneous coordinate permutations preserve membership in a box.
theorem inside_orders (x n : Row) (σ : Equiv.Perm Axis) :
    Inside (orders n σ).1 (orders n σ).2.1 (orders n σ).2.2 x ↔
      Inside n.1 n.2.1 n.2.2 (orders x σ.symm) := by sorry

def column (L : List Row) (k : Axis) (i : Fin L.length) := get (L.get i) k

-- §5 Each column of a verified template uses exactly its declared alphabet.
theorem covers (h : Valid t) (k : Axis) :
    Covers (column t.rows k) (get t.support k) := by sorry

-- §5 For a fixed orientation, the number of presentations is the product of the three falling factorials.
theorem presented_card (h : Valid t) (n : Row) (σ : Equiv.Perm Axis) :
    Fintype.card (Presented t.rows n σ) =
      (orders n σ).1.descFactorial t.support.1 * (orders n σ).2.1.descFactorial t.support.2.1 *
        (orders n σ).2.2.descFactorial t.support.2.2 := by sorry

variable {n m : Row}

-- §5 A distance-preserving relabelling transports the equalizer test to the new box.
theorem transfer {L : List Row} (p : Presentation L n) (u : Row)
    (e : Equiv.Perm Row)
    (he : ∀ i, e (L.get i) = encode (n:=n) (p.2.val i))
    (hb : ∀ x, Inside u.1 u.2.1 u.2.2 x ↔ Inside m.1 m.2.1 m.2.2 (e x))
    (hd : ∀ x y, D (e x) (e y) = D x y) :
    Survives (n:=n) m (image p) ↔ EqualList u.1 u.2.1 u.2.2 L := by sorry

-- §5 Survival in a larger box is equivalent to the support and spare-letter test in template order.
theorem survives_iff (h : Valid t)
    (h1 : n.1 ≤ m.1) (h2 : n.2.1 ≤ m.2.1) (h3 : n.2.2 ≤ m.2.2)
    (p : Presentation t.rows n) :
    Survives (n:=n) m (image p) ↔
      fit t (orders m p.1).1 (orders m p.1).2.1 (orders m p.1).2.2 = true := by sorry

-- §5 Summing over the six orientations counts all surviving presentations before division by the stabilizer.
theorem total_card (h : Valid t)
    (h1 : n.1 ≤ m.1) (h2 : n.2.1 ≤ m.2.1) (h3 : n.2.2 ≤ m.2.2) :
    Fintype.card {p : Presentation t.rows n // Survives (n:=n) m (image p)} =
      ∑ σ : Equiv.Perm Axis, countAt t (orders n σ) (orders m σ) := by sorry

end
end Embedding
end Hamming
