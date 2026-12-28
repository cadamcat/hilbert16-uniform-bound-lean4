import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.EarlierChild
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.FiniteChildren
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.RealStep
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.TerminalRealDecay
import Hilbert16.Retest.PrefixSupport
/-!
# Downward induction on the depth of a zero subtree

Every requested real order passes finitely many earlier children. Their
upgrades use only the next depth. Constants and starts are chosen for the
original selected prefix after the order is fixed.
Source: 03-separation.tex:1211–1287.
-/

noncomputable section
namespace Hilbert16.PackageProofs.ZeroSubtreePreliminary
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The next selected prefix remains a zero subtree after appending any
exponent. Source: 03-separation.tex:1240–1252. -/
theorem updated_prefix_zero {p : Fin m} {ell : Space m}
    (zero : ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩)
    (c : ℝ) (hp : p.val + 1 < m) :
    ZeroSubtree C.tree ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := by
  intro sign ν hmatch
  apply zero sign ν
  intro i
  have h := hmatch (Fin.castSucc i)
  have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
    intro heq
    have hv := congrArg Fin.val heq
    exact (ne_of_lt i.isLt) hv
  simpa only [prefixCoefficients, Fin.coe_castSucc, Function.update_of_ne hne] using h

/-- Every selected zero prefix has every fixed real decay order. Each
sibling is upgraded at the next depth before the chosen child is isolated.
Source: 03-separation.tex:1211–1287. -/
theorem zero_prefix_real_decay (d : ℕ) :
    ∀ (p : Fin m), m - p.val = d → ∀ (ell : Space m)
      (G : SelectedCoupledPrefix V p ell)
      (zero : ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩)
      (N : ℝ), 0 < N → ∃ M start : ℝ, 0 < M ∧ ∀ sign (u : ℝ), start ≤ u →
        ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
          M * Real.exp (-N * G.test.path.scale p u) := by
  classical
  induction d using Nat.strong_induction_on with
  | h d IH =>
    intro p hd ell G zero N hN
    by_cases last : p.val + 1 = m
    · exact terminal_prefix_real_decay G last zero N
    · have hp : p.val + 1 < m := by have := p.isLt; omega
      have hdepth : m - (p.val + 1) < d := by omega
      have childDecay : ∀ (c : ℝ) (earlier : EarlierChildrenUpgraded G c)
          (I : ChildIsolation G c earlier hp) (N' : ℝ), 0 < N' →
          ∃ M start : ℝ, 0 < M ∧ ∀ sign (u : ℝ), start ≤ u →
            ‖(I.next.coupled.packet () sign).value (u : ℂ)‖ ≤
              M * Real.exp (-N' * I.next.test.path.scale ⟨p.val + 1, hp⟩ u) := by
        intro c earlier I N' hN'
        exact IH (m - (p.val + 1)) hdepth ⟨p.val + 1, hp⟩ rfl
          (Function.update ell p c) I.next (updated_prefix_zero zero c hp) N' hN'
      let a := N * Real.exp 1 + 1
      have earlier : EarlierChildrenUpgraded G a := earlier_upgrades_of_step (by
        intro c hc below
        let ec : EarlierChildrenUpgraded G c := fun c' hc' =>
          below c' ⟨hc'.1, (show c' < c from hc'.2).trans (show c < a from hc.2)⟩
            (show c' < c from hc'.2)
        exact (earlier_child_upgrade_of_preliminary ec (child_zero_of_subtree_zero zero c)
          (fun I B => prefix_preliminary_of_real_decay I.next B (childDecay c ec I))).some)
      let I := (Packages.separation_finite_child_isolation G a earlier hp).some
      exact real_decay_of_isolated_child G I N hN (by dsimp [a]; linarith)
        (childDecay a earlier I)

end Hilbert16.PackageProofs.ZeroSubtreePreliminary
