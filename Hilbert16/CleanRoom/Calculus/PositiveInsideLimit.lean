import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveInsideTransfer
import Hilbert16.Retest.FormalArray
/-! # The inside value limit along one sequence

Along anchored points of the inner terminal domains of a terminal family with real limit `t`, placed in the room of a
band at or below the inner edge of its own collar, the zero-prefix raw of that band of any evaluation with the same
input and the same lift of the band at the points converges together with the terminal coefficient at its own ordinary
input. The raws are those of the selected tests at the points; the ordinary inputs converge to `t` in the ordinary
window. Source: `03-separation.tex:1148–1166,1288–1299,1409–1427`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The coefficient extension at the input of a test is the coefficient at its ordinary value. -/
theorem ordinaryCoefficientExtension_input {R : PacketRequest m n k b} (U : PacketTest F n b R)
    (f : ComplexSpace n → ℂ) (z : ℂ) :
    ordinaryCoefficientExtension (k := k) f (U.input z) = f (U.ordinary.value z) := by
  simp only [ordinaryCoefficientExtension, PacketTest.input, Fin.append_left]

/-- Along anchored points of the inner terminal domains, the ordinary values of the selected tests converge to the
target of the ordinary window. -/
theorem tendsto_ordinary_of_window {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m} {a : ℝ}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily V p ell a last) {t : Space n}
    (window : TerminalOrdinaryWindow T t) (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q)
    (anchor : ∀ q, (z q).re = T.anchor q) :
    Tendsto (fun q => (T.isolated q).next.test.ordinary.value (z q)) atTop (𝓝 (fun j => (t j : ℂ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [window.slow_window 1 ε one_pos hε] with q hq
  rw [dist_eq_norm]
  exact hq (z q) (subset_closure (domain q)) (by rw [anchor q, sub_self, abs_zero]; exact zero_le_one)

/-- The exponent-zero coefficient of the packet of a terminal family is continuous at the target of an ordinary window:
the target lies in the ordinary compact set, inside the domain where the coefficient is analytic. -/
theorem continuousAt_coefficient_of_window {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily V p (0 : Space m) 0 last) {t : Space n}
    (window : TerminalOrdinaryWindow T t) :
    ContinuousAt (C.coefficient true 0).value (fun l => (t l : ℂ)) := by
  have key : ∀ E : Space m, E = 0 → (fun l => (t l : ℂ)) ∈ (C.coefficient true E).domain →
      (fun l => (t l : ℂ)) ∈ (C.coefficient true 0).domain := by
    rintro E rfl h
    exact h
  have hmem := key _ (by funext l; simp only [Function.update]; split <;> simp)
    (T.coefficient_room true window.target_room)
  exact ((C.coefficient true 0).analytic _ hmem).continuousAt

/-- Along anchored points of the inner terminal domains in the room of a band at or below the inner edge of its own
collar, with gaps to the previous band on its collar tending to zero, the zero-prefix raw of the band of any evaluation
with the same input and the same lift of the band at the points minus the terminal coefficient at its ordinary input
tends to zero. Source: `03-separation.tex:1148–1166,1288–1299,1409–1427`; `04-calculus.tex:561–575`. -/
theorem tendsto_inside_value_sub_target {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily V p (0 : Space m) 0 last) {t : Space n}
    (limits : TerminalWindowLimits T t) (ordinaryWindow : TerminalOrdinaryWindow T t)
    (continuous : ContinuousAt (C.coefficient true 0).value (fun j => (t j : ℂ)))
    (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℕ → ℂ)
    (domain : ∀ q, z q ∈ T.domain q) (anchor : ∀ q, (z q).re = T.anchor q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩)
    (δ : ℕ → ℝ) (nonneg : ∀ q, 0 ≤ δ q) (small : Tendsto δ atTop (𝓝 0))
    (gap : ∀ q, ∀ h : 0 < j.val,
      z q ∈ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨(⟨j.val - 1, by omega⟩ : Fin m).castSucc, 0⟩ ∧
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨(⟨j.val - 1, by omega⟩ : Fin m).castSucc, 0⟩).jet [] (z q) -
        (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)‖ ≤ δ q)
    {R : PacketRequest m n k b} (U : ℕ → PacketTest F n b R) (E : ∀ q, PacketEvaluation C (U q))
    (lift : ∀ q, (E q).lift sign j = ((T.isolated q).next.evaluation ()).lift sign j)
    (input : ∀ q, (U q).input (z q) = (T.isolated q).next.test.input (z q))
    (rawE : ∀ q, z q ∈ (E q).domain sign ⟨j.castSucc, 0⟩) :
    Tendsto (fun q => ‖((E q).raw sign ⟨j.castSucc, 0⟩).jet [] (z q) -
      ordinaryCoefficientExtension (C.coefficient true 0).value ((U q).input (z q))‖) atTop (𝓝 0) := by
  have hS := tendsto_raw_of_terminal_in_band T limits sign j hj z domain anchor selects room below coupled window raw
    δ nonneg small gap
  have hcoef : T.coefficient true t = (C.coefficient true 0).value (fun j => (t j : ℂ)) := by
    unfold ControlledTerminalFamily.coefficient
    refine congrArg (fun e : Space m => (C.coefficient true e).value (fun j => (t j : ℂ))) ?_
    funext i
    simp only [Function.update]
    split <;> simp
  rw [hcoef] at hS
  have hord := tendsto_ordinary_of_window T ordinaryWindow z domain anchor
  have htarget : Tendsto (fun q => ordinaryCoefficientExtension (C.coefficient true 0).value ((U q).input (z q)))
      atTop (𝓝 ((C.coefficient true 0).value (fun j => (t j : ℂ)))) := by
    have h := continuous.tendsto.comp hord
    refine h.congr (fun q => ?_)
    simp only [Function.comp_apply]
    rw [input q, ordinaryCoefficientExtension_input]
  have hE : ∀ q, ((E q).raw sign ⟨j.castSucc, 0⟩).jet [] (z q) =
      (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q) := fun q =>
    raw_jet_eq_of_same_input (E q) ((T.isolated q).next.evaluation ()) sign j 0 (lift q) (input q) (rawE q) (raw q) []
  have hdiff := (hS.sub htarget).norm
  rw [sub_self, norm_zero] at hdiff
  refine hdiff.congr (fun q => ?_)
  rw [hE q]

#print axioms ordinaryCoefficientExtension_input
#print axioms continuousAt_coefficient_of_window
#print axioms tendsto_ordinary_of_window
#print axioms tendsto_inside_value_sub_target

end Hilbert16.CleanRoom
