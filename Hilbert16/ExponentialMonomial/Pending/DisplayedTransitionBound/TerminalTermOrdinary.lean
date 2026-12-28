import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalCoefficientBounds
import Hilbert16.ExponentialMonomial.Pending.TerminalTaylorValues
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.ExponentialMonomial.TerminalTaylorValuation
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.Retest.FormalArray
/-! # Ordinary representatives of individual terminal Taylor coefficients -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The ordinary representative of a single terminal Taylor coefficient. -/
def terminalTermOrdinary (C : PacketCore Tag F n b) (sign : Bool) {d : ℕ}
    (hm : d = m) (τ : TaylorTerm m d) :
    OrdinaryCoefficient n b (leafGerm C sign [hm ▸ τ]) :=
  leafOrdinary C sign [hm ▸ τ]

/-- All full-length rate terms disappear in the terminal ordinary value. -/
theorem terminalTermOrdinary_value (C : PacketCore Tag F n b) (sign : Bool) {d : ℕ}
    (hm : d = m) (τ : TaylorTerm m d) (x : ComplexSpace (n + k)) :
    (terminalTermOrdinary C sign hm τ).value (ordinaryProjection x) =
      τ.value (terminalChildValuation C sign hm x) := by
  subst d
  have hv : terminalChildValuation C sign (rfl : m = m) x =
      terminalTermValuation C sign (ordinaryProjection x) := by
    unfold terminalChildValuation terminalTermValuation
    congr 1
  rw [hv]
  simpa only [terminalTermOrdinary, leafOrdinary, List.map_singleton, List.sum_singleton] using
    leafValue_eq_terminalTermValues C sign [τ] (ordinaryProjection x)

/-- The ordinary coefficient is defined wherever all its actual factors and
all zero-prefix background coefficients are defined. -/
theorem terminalTermOrdinary_mem_domain (C : PacketCore Tag F n b) (sign : Bool) {d : ℕ}
    (hm : d = m) (τ : TaylorTerm m d) (x : ComplexSpace n)
    (hfac : ∀ f ∈ τ.factors, x ∈ ((C.backgroundAtlas f.1).coefficient sign
      (fun i => f.2 (Fin.cast hm.symm i))).domain)
    (hbg : ∀ l : Fin m, x ∈ ((C.backgroundAtlas l).coefficient sign 0).domain) :
    x ∈ (terminalTermOrdinary C sign hm τ).domain := by
  subst d
  refine ⟨Set.mem_iInter₂.mpr ?_, Set.mem_iInter.mpr hbg⟩
  intro f hf
  exact hfac f (by simpa only [termFactors, List.flatMap_singleton, List.mem_toFinset] using hf)

/-- A finite collection of terminal Taylor coefficients has one ordinary
sublist jet bound on a compact subset of its original coefficient domains. -/
theorem terminalSeries_coefficients_jets_bounded
    (C : PacketCore Tag F n b) (sign : Bool) {d : ℕ} (hm : d = m)
    (P : TaylorSeries m d) (W : Finset (List (ComplexDerivativeSlot (n + k))))
    (hW : ∀ word ∈ W, ∀ v, v.Sublist word → v ∈ W)
    {Kc : Set (ComplexSpace n)} (hKc : IsCompact Kc)
    (hfac : ∀ p ∈ P, ∀ f ∈ p.2.factors, Kc ⊆
      ((C.backgroundAtlas f.1).coefficient sign (fun i => f.2 (Fin.cast hm.symm i))).domain)
    (hbg : ∀ l : Fin m, Kc ⊆ ((C.backgroundAtlas l).coefficient sign 0).domain) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p ∈ P, ∀ word ∈ W,
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ Kc →
        SubJetBound (fun y => p.2.value (terminalChildValuation C sign hm y)) x word D := by
  have hdom : ∀ p ∈ P, Kc ⊆ (terminalTermOrdinary C sign hm p.2).domain := by
    intro p hp x hx
    exact terminalTermOrdinary_mem_domain C sign hm p.2 x
      (fun f hf => hfac p hp f hf hx) (fun l => hbg l hx)
  let f : (ℝ × TaylorTerm m d) × List (ComplexDerivativeSlot (n + k)) → ℝ := fun v =>
    if hp : v.1 ∈ P then
      (ordinaryCoefficient_jet_bounded (k := k) (terminalTermOrdinary C sign hm v.1.2)
        hKc (hdom v.1 hp) v.2).choose
    else 1
  let budgets := P.flatMap fun p => W.toList.map fun w => max 1 (f (p, w))
  have hn : ∀ v ∈ budgets, 0 ≤ v := by
    intro v hv
    obtain ⟨p, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact zero_le_one.trans (le_max_left _ _)
  let D := 1 + budgets.sum
  have hD : 1 ≤ D := by dsimp [D]; linarith [List.sum_nonneg hn]
  refine ⟨D, hD, ?_⟩
  intro p hp word hw x hx v hv
  have hvW := hW word hw v hv
  have hmem : max 1 (f (p, v)) ∈ budgets :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hvW, rfl⟩⟩
  have hsum := List.single_le_sum hn _ hmem
  have hb := (ordinaryCoefficient_jet_bounded (k := k) (terminalTermOrdinary C sign hm p.2)
    hKc (hdom p hp) v).choose_spec x hx
  have heq : (fun y => p.2.value (terminalChildValuation C sign hm y)) =
      fun y => (terminalTermOrdinary C sign hm p.2).value (ordinaryProjection y) :=
    funext fun y => (terminalTermOrdinary_value C sign hm p.2 y).symm
  rw [heq]
  apply hb.trans
  have hf : f (p, v) = (ordinaryCoefficient_jet_bounded (k := k)
      (terminalTermOrdinary C sign hm p.2) hKc (hdom p hp) v).choose := by
    simp only [f, dite_eq_left hp]
  rw [← hf]
  have hh := le_max_right (1 : ℝ) (f (p, v))
  dsimp [D]
  linarith

end Hilbert16.ExponentialMonomial
