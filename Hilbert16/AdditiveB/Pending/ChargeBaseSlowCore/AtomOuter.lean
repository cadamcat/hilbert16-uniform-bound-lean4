import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # An outer series with a prefactor as an atom -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink
  chargeArguments chargeFringeTerm chargePrefactor)
open scoped BigOperators

/-- A prefactor times an actual outer quantity with an outer series (no slots) is the value of an atom.
Proof sketch: `slots := 0` (`ComplexSpace 0` is a point), `center := 0`, `radius := 1`, `outer j q ζ w v := O.outer j q ζ w`, `outerFormal`
likewise, `formalRadius := O.formalRadius`, `gevrey := O.gevrey`; all fields from those of `O` (`Fin 0` slots: `inner`, `inner_mem`,
`formal_mem`, `infinite_mem` by `Fin.elim0`, `formalRadius_le` vacuous). `outerActual R q Q w v := f R q Q w`, link from `hf` (the slot
variable is unused). Source: `06-additive.tex:1162–1196`. -/
theorem SlowChargeAtom.exists_ofOuter {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (π : ℤ × ℤ × ℕ × ℕ) (O : SlowChargeOuter r θ₀ α₀ room upper) {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hf : SlowChargeOuterLink d s₀ O f) :
    ∃ A : SlowChargeAtom d r θ₀ s₀ α₀ room upper, ∀ R q Q w,
      A.value R q Q w = chargePrefactor d π q Q * f R q Q w := by
  have hfst1 : AnalyticOnNhd ℂ
      (fun p : ℂ × ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0) => p.1) Set.univ :=
    analyticOnNhd_fst
  have hsnd1 : AnalyticOnNhd ℂ
      (fun p : ℂ × ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0) => p.2) Set.univ :=
    analyticOnNhd_snd
  have hfst2 : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0 => p.1) Set.univ :=
    analyticOnNhd_fst
  have hsnd2 : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0 => p.2) Set.univ :=
    analyticOnNhd_snd
  have hfst3 : AnalyticOnNhd ℂ (fun p : ComplexSpace a × ComplexSpace 0 => p.1) Set.univ :=
    analyticOnNhd_fst
  have hp21 : AnalyticOnNhd ℂ
      (fun p : ℂ × ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0) => p.2.1) Set.univ :=
    hfst2.comp hsnd1 (Set.mapsTo_univ _ _)
  have hp221 : AnalyticOnNhd ℂ
      (fun p : ℂ × ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0) => p.2.2.1) Set.univ :=
    hfst3.comp (hsnd2.comp hsnd1 (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  have hp21' : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0 => p.2.1) Set.univ :=
    hfst3.comp hsnd2 (Set.mapsTo_univ _ _)
  have hprod3 : ∀ s : Set (ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0),
      AnalyticOnNhd ℂ (fun p => (p.1, p.2.1, p.2.2.1)) s := fun s =>
    AnalyticOnNhd.mono (AnalyticOnNhd.prod hfst1 (AnalyticOnNhd.prod hp21 hp221)) (Set.subset_univ s)
  have hprod2 : ∀ s : Set ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0),
      AnalyticOnNhd ℂ (fun p => (p.1, p.2.1)) s := fun s =>
    AnalyticOnNhd.mono (AnalyticOnNhd.prod hfst2 hp21') (Set.subset_univ s)
  have houter : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0 => O.outer j p.1 p.2.1 p.2.2.1)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ Metric.ball (0 : ComplexSpace 0) 1) := by
    intro j
    refine (O.outer_analytic j).comp (hprod3 _) ?_
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have houterFormal : ∀ j k : ℕ, AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 0 => O.outerFormal j k p.1 p.2.1)
      (Metric.ball 0 O.formalRadius ×ˢ room ×ˢ Metric.ball (0 : ComplexSpace 0) 1) := by
    intro j k
    refine (O.outerFormal_analytic j k).comp (hprod2 _) ?_
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  let outer0 : SlowChargeOuterSlots 0 r θ₀ α₀ room upper :=
    { center := 0
      radius := 1
      radius_pos := one_pos
      outer := fun j q ζ w _ => O.outer j q ζ w
      outerFormal := fun j k ζ w _ => O.outerFormal j k ζ w
      formalRadius := O.formalRadius
      formalRadius_gt := O.formalRadius_gt
      gevrey := O.gevrey
      one_le_gevrey := O.one_le_gevrey
      outer_analytic := houter
      outer_bound := fun j q ζ w _ hq hζ hw _ => O.outer_bound j q ζ w hq hζ hw
      outerFormal_analytic := houterFormal
      outerFormal_bound := fun j k ζ w _ hζ hw _ => O.outerFormal_bound j k ζ w hζ hw
      outer_formal := by
        obtain ⟨p₀, hp₀, H⟩ := O.outer_formal
        refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
        obtain ⟨dec, con, hdc, hcon, h⟩ := H p hp hpp
        exact ⟨dec, con, hdc, hcon, fun j q ζ w _ hq hζ hw _ J h1 h2 => h j q ζ w hq hζ hw J h1 h2⟩ }
  let term : SlowChargeTerm d r θ₀ α₀ room upper :=
    { prefactor := π
      slots := 0
      outer := outer0
      inner := fun i => i.elim0
      formalRadius_le := fun i => i.elim0
      inner_mem := fun i => i.elim0
      formal_mem := fun i => i.elim0
      infinite_mem := fun i => i.elim0 }
  refine ⟨{ term := term
            outerActual := fun R q Q w _ => f R q Q w
            innerActual := fun i => i.elim0
            outer_link := ?_
            inner_link := fun i => i.elim0 }, fun R q Q w => rfl⟩
  obtain ⟨p₀, hp₀, H⟩ := hf
  refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
  obtain ⟨T, dec, con, hdc, hcon, h⟩ := H p hp hpp
  exact ⟨T, dec, con, hdc, hcon, fun q Q hQ hT w hw R h1 h2 h3 v _ J h4 h5 =>
    h q Q hQ hT w hw R h1 h2 h3 J h4 h5⟩

end Hilbert16.AdditiveB
