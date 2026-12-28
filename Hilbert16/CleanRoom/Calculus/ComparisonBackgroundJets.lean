import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CompositeJets
import Hilbert16.CleanRoom.FrameSeed
/-! # The real background jets of an actual old ordinary interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped ContDiff Topology

open private composition_jet from Hilbert16.CleanRoom.Calculus.CompositeJets

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- Changing an ordinary test to one with the prescribed finite real
jets preserves the real background jets of the old chart at that
column. The actual complex background here is read at the ordinary
test, using the same fixed chart extension as its flag seed.
Source: `02-flags.tex:352–364,735–749`; `04-calculus.tex:795–812,831–855`. -/
theorem FlagChartExtension.backgroundJets_of_ordinary_jets (E : FlagChartExtension C)
    {N r : ℕ} (T : OrdinaryTest n b N) (reference : ℝ → Space n) {t : ℝ}
    (inside : (t : ℂ) ∈ T.domain) (chart : T.real_reference t ∈ ball b E.radius)
    (smooth : ContDiffAt ℝ r T.real_reference t) (smoothRef : ContDiffAt ℝ r reference t)
    (jets : ∀ a ≤ r, ∀ j,
      realJet a (fun x => (T.real_reference x j : ℂ)) t =
        realJet a (fun x => (reference x j : ℂ)) t) :
    ∀ a ≤ r, ∀ l,
      realJet a (fun x : ℝ => E.background (T.value x) l) t =
        realJet a (fun x => (C.background (reference x) l : ℂ)) t := by
  have realAgreement : ∀ᶠ x : ℝ in 𝓝 t, T.value (x : ℂ) = complexify (T.real_reference x) := by
    have target : ∀ᶠ x : ℝ in 𝓝 t, (x : ℂ) ∈ T.domain :=
      Complex.continuous_ofReal.continuousAt.eventually (T.domain_open.mem_nhds inside)
    filter_upwards [target] with x hx
    exact T.real_agreement x hx
  have staysInChart : ∀ᶠ x in 𝓝 t, T.real_reference x ∈ ball b E.radius :=
    smooth.continuousAt.eventually (isOpen_ball.mem_nhds chart)
  have actual (l : Fin m) : (fun x : ℝ => E.background (T.value x) l) =ᶠ[𝓝 t]
      (fun x => (C.background (T.real_reference x) l : ℂ)) := by
    filter_upwards [realAgreement, staysInChart] with x real atChart
    rw [real, E.real_agreement _ atChart l]
  have vectorJets (a : ℕ) (ha : a ≤ r) :
      iteratedFDeriv ℝ a T.real_reference t = iteratedFDeriv ℝ a reference t := by
    have ord : (a : ℕ∞ω) ≤ r := by exact_mod_cast ha
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    congr 1
    funext j
    let L : Space n →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
    have observe : iteratedDeriv a (L ∘ T.real_reference) t = iteratedDeriv a (L ∘ reference) t := by
      change iteratedDeriv a (fun x => (T.real_reference x j : ℂ)) t =
        iteratedDeriv a (fun x => (reference x j : ℂ)) t
      simpa only [iteratedDeriv_eq_iterate, realJet] using jets a ha j
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_left smooth ord, L.iteratedFDeriv_comp_left smoothRef ord] at observe
    exact Complex.ofReal_injective observe
  intro a ha l
  let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
  have oldSmooth : ContDiffAt ℝ r (L ∘ C.background) (T.real_reference t) :=
    L.contDiff.comp_contDiffAt _ ((C.background_analytic _ (E.ball_inside (ball_subset_closedBall chart))).contDiffAt)
  have compare := composition_jet smooth smoothRef oldSmooth vectorJets a ha
  have same : realJet a (fun x : ℝ => E.background (T.value x) l) t =
      realJet a (fun x => (C.background (T.real_reference x) l : ℂ)) t := by
    simpa only [realJet, ← iteratedDeriv_eq_iterate] using (actual l).iteratedDeriv_eq a
  exact same.trans compare

#print axioms FlagChartExtension.backgroundJets_of_ordinary_jets

end Hilbert16.CleanRoom
