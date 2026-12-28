import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Finite isolation of the first paired leaf

The chain has one prefix for each scale. Each step retains its actual earlier
raw children and the fixed inner seams. The final multiplier is evaluated in
the same inner background as the coupled function.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- A first differing coordinate gives strict order in the recursive
first-coordinate-first exponent representation. -/
theorem exponentOfCoordinates_lt_of_first_difference {m : ℕ} (x y : Space m)
    (j : Fin m) (earlier : ∀ i, i < j → x i = y i) (strict : x j < y j) :
    exponentOfCoordinates m x < exponentOfCoordinates m y := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    change toLex (x 0, exponentOfCoordinates m (Fin.tail x)) <
      toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj : j = 0
    · exact Or.inl (by simpa [hj] using strict)
    · have hpos : 0 < j.val := by
        have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        omega
      have hzero : (0 : Fin (m + 1)) < j := by exact hpos
      refine Or.inr ⟨earlier 0 hzero, ?_⟩
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by apply Fin.ext; dsimp [j']; omega
      apply ih (Fin.tail x) (Fin.tail y) j'
      · intro i hi
        exact earlier i.succ (by rw [← hj']; exact Fin.succ_lt_succ_iff.mpr hi)
      · simpa only [Fin.tail, hj'] using strict

/-- The first paired leaf kills every whole subtree preceding any of its
prefixes. This uses germ zero, including both lateral arrays. -/
theorem firstPaired_earlier_subtrees {ν : Retest.FlagExponent m}
    (first : FirstPairedExponent C ν) (p : ℕ) :
    EarlierSubtreesZero C.tree (exponentCoordinates m ν) p := by
  intro sign μ hμ
  obtain ⟨j, _, earlier, strict⟩ := hμ
  have hlt := exponentOfCoordinates_lt_of_first_difference
    (exponentCoordinates m μ) (exponentCoordinates m ν) j earlier strict
  simp only [exponentOfCoordinates_coordinates] at hlt
  exact first.2 sign μ hlt

/-- An earlier child of a selected first-leaf prefix has zero terminal
subtree even if its actual outer raw function is nonzero. -/
theorem firstPaired_earlier_child {ν : Retest.FlagExponent m}
    (first : FirstPairedExponent C ν) (p : Fin m) (a : ℝ)
    (ha : a < exponentCoordinates m ν p) :
    ZeroSubtree C.tree (PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) := by
  intro sign μ extension
  apply firstPaired_earlier_subtrees first (p.val + 1) sign μ
  refine ⟨p, by omega, ?_, ?_⟩
  · intro i hi
    have h := extension (⟨i.val, by change i.val < p.val + 1; omega⟩)
    change exponentCoordinates m μ i =
      (Fin.snoc (prefixCoefficients (exponentCoordinates m ν) p) a : Space (p.val + 1))
        (⟨i.val, by omega⟩ : Fin (p.val + 1)) at h
    have hi' : (⟨i.val, by omega⟩ : Fin (p.val + 1)) =
        (⟨i.val, hi⟩ : Fin p.val).castSucc := rfl
    simpa only [hi', Fin.snoc_castSucc, prefixCoefficients] using h
  · have h := extension (Fin.last p.val)
    change exponentCoordinates m μ p =
      (Fin.snoc (prefixCoefficients (exponentCoordinates m ν) p) a : Space (p.val + 1)) (Fin.last p.val) at h
    have heq : exponentCoordinates m μ p = a := by simpa only [Fin.snoc_last] using h
    exact heq.trans_lt ha

/-- The last band exists because an actual packet has a first band. -/
def packetLastBand (C : PacketCore Tag F n b) : Fin m :=
  ⟨m - 1, by have h := C.firstBand.isLt; omega⟩

@[simp] theorem packetLastBand_last (C : PacketCore Tag F n b) :
    (packetLastBand C).val + 1 = m := by
  have h := C.firstBand.isLt
  dsimp [packetLastBand]
  omega

/-- A finite first-leaf chain on one selected complete path. The intermediate
objects are exactly the inputs and outputs of finite child isolation; no raw
zero subtree is discarded. The normalization identity is on actual local
representatives, before any target sequence is substituted.
Source: 03-separation.tex:1065–1116,1288–1326. -/
structure FirstLeafIsolation (V : PacketPathSupply C D)
    (ν : Retest.FlagExponent m) (h : V.History) where
  node : ∀ p : Fin m, SelectedCoupledPrefix V p (exponentCoordinates m ν)
  extension : LaterRequestExtension (V.state h).request (node C.firstBand).request
  same_path : ∀ p, SamePacketPath ((V.state h).family.test ()) (node p).test
  anchor : ∀ p, ((V.state h).family.test ()).workingAnchor ≤ (node p).test.workingAnchor
  lifts : ∀ p, ((node p).evaluation ()).lift = ((V.state h).evaluation ()).lift
  earlier : ∀ (p : Fin m), p.val + 1 < m →
    EarlierChildrenUpgraded (node p) (exponentCoordinates m ν p)
  step : ∀ p hp,
    ChildIsolation (node p) (exponentCoordinates m ν p) (earlier p hp) hp
  step_next : ∀ p hp, HEq (step p hp).next (node ⟨p.val + 1, hp⟩)
  terminal_earlier : EarlierTerminalZero (node (packetLastBand C))
    (exponentCoordinates m ν (packetLastBand C))
  terminal : TerminalIsolation (node (packetLastBand C))
    (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) terminal_earlier
  normalization : ∀ sign z,
    z ∈ coupledInterior terminal.next.test.geometry sign C.firstBand (packetLastBand C) →
    z ∈ terminalCoupledDomain terminal.narrowing.geometry sign (packetLastBand C) →
    ∀ (r : RepresentativeAt C.central
      ((terminal.next.evaluation ()).lift sign C.firstBand) (terminal.next.test.input z))
      (L : ∀ j, RepresentativeAt (C.logarithm sign C.firstBand j)
        ((terminal.next.evaluation ()).lift sign C.firstBand) (terminal.next.test.input z)),
      terminal.value sign z =
        Complex.exp (∑ j, (exponentCoordinates m ν j : ℂ) * Complex.exp (L j).value) * r.value

end Hilbert16.Blueprint
