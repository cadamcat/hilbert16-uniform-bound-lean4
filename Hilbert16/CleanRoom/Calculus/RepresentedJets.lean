import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.ComplexCurveJets
import Hilbert16.CleanRoom.Calculus.JetTargetStrips
import Hilbert16.CleanRoom.Calculus.ServedJets
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Vertical jets of a represented function along matched curves

A function given near a point as one smooth representative along a curve of complex inputs has, along any other
curve with the same vertical jets up to the second order at the point, the vertical jets of the given function. The
input of a test is holomorphic, so smooth along vertical lines.
Source: `04-calculus.tex:95–127,795–855,940–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

/-- A curve of complex inputs which is holomorphic at a point is smooth along the vertical line through it. -/
theorem contDiffAt_vertical_of_analyticAt_pi {p : ℕ} {Ψ : ℂ → ComplexSpace p} (u : ℝ) {t : ℝ}
    (hΨ : AnalyticAt ℂ Ψ ((u : ℂ) + Complex.I * t)) {r : WithTop ℕ∞} :
    ContDiffAt ℝ r (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w)) t :=
  (hΨ.contDiffAt.restrict_scalars ℝ).comp t (contDiff_verticalLine u).contDiffAt

/-- The vertical jets of a function represented along one curve are its jets along every curve with the same vertical
jets up to the second order. Source: `04-calculus.tex:95–127,795–855,940–1004`. -/
theorem realJet_represented_eq {p : ℕ} {g : ComplexSpace p → ℂ} {U : Set (ComplexSpace p)} (openU : IsOpen U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U) {Ψ Φ : ℂ → ComplexSpace p} {D : ℂ → ℂ} {V : Set ℂ} (openV : IsOpen V)
    {u v : ℝ} (inV : (u : ℂ) + Complex.I * v ∈ V) (represented : ∀ w ∈ V, Ψ w ∈ U ∧ g (Ψ w) = D w)
    (smoothΨ : ContDiffAt ℝ 2 (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w)) v)
    (smoothΦ : ContDiffAt ℝ 2 (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w)) v)
    (value : Φ ((u : ℂ) + Complex.I * v) = Ψ ((u : ℂ) + Complex.I * v))
    (first : ∀ j, realJet 1 (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w) j) v =
      realJet 1 (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w) j) v)
    (second : ∀ j, realJet 2 (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w) j) v =
      realJet 2 (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w) j) v) :
    ∀ a ≤ 2, realJet a (fun w : ℝ => g (Φ ((u : ℂ) + Complex.I * w))) v =
      realJet a (fun w : ℝ => D ((u : ℂ) + Complex.I * w)) v := by
  have inU : Φ ((u : ℂ) + Complex.I * v) ∈ U := by rw [value]; exact (represented _ inV).1
  have outer : ContDiffAt ℝ 2 g (Φ ((u : ℂ) + Complex.I * v)) :=
    (smooth.contDiffAt (openU.mem_nhds inU)).of_le
      (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
  have jets : ∀ a ≤ 2, ∀ j, realJet a (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w) j) v =
      realJet a (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w) j) v := by
    intro a ha j
    interval_cases a
    · exact congrFun value j
    · exact first j
    · exact second j
  have chain := realJet_comp_eq_of_complexJets smoothΦ smoothΨ outer jets
  have line : Continuous fun w : ℝ => (u : ℂ) + Complex.I * w :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have near : ∀ᶠ w : ℝ in 𝓝 v, (u : ℂ) + Complex.I * (w : ℂ) ∈ V :=
    line.continuousAt.preimage_mem_nhds (openV.mem_nhds inV)
  have agree : (fun w : ℝ => g (Ψ ((u : ℂ) + Complex.I * w))) =ᶠ[𝓝 v]
      fun w : ℝ => D ((u : ℂ) + Complex.I * w) :=
    near.mono fun w hw => (represented _ hw).2
  intro a ha
  rw [chain a ha, realJet_congr_nhds agree a]

/-- The vertical jets up to any order of a function represented along one curve are its jets along every curve with
the same vertical jets up to that order. Source: `04-calculus.tex:95–127,795–855,940–1004`. -/
theorem realJet_represented_eq_of_le {p : ℕ} {g : ComplexSpace p → ℂ} {U : Set (ComplexSpace p)} (openU : IsOpen U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U) {Ψ Φ : ℂ → ComplexSpace p} {D : ℂ → ℂ} {V : Set ℂ} (openV : IsOpen V)
    {u v : ℝ} (inV : (u : ℂ) + Complex.I * v ∈ V) (represented : ∀ w ∈ V, Ψ w ∈ U ∧ g (Ψ w) = D w) {r : ℕ}
    (smoothΨ : ContDiffAt ℝ r (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w)) v)
    (smoothΦ : ContDiffAt ℝ r (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w)) v)
    (value : Φ ((u : ℂ) + Complex.I * v) = Ψ ((u : ℂ) + Complex.I * v))
    (jets : ∀ a, 0 < a → a ≤ r → ∀ j, realJet a (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w) j) v =
      realJet a (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w) j) v) :
    ∀ a ≤ r, realJet a (fun w : ℝ => g (Φ ((u : ℂ) + Complex.I * w))) v =
      realJet a (fun w : ℝ => D ((u : ℂ) + Complex.I * w)) v := by
  have inU : Φ ((u : ℂ) + Complex.I * v) ∈ U := by rw [value]; exact (represented _ inV).1
  have outer : ContDiffAt ℝ r g (Φ ((u : ℂ) + Complex.I * v)) :=
    (smooth.contDiffAt (openU.mem_nhds inU)).of_le (by exact_mod_cast le_top)
  have all : ∀ a ≤ r, ∀ j, realJet a (fun w : ℝ => Φ ((u : ℂ) + Complex.I * w) j) v =
      realJet a (fun w : ℝ => Ψ ((u : ℂ) + Complex.I * w) j) v := by
    intro a ha j
    by_cases a0 : a = 0
    · subst a0
      exact congrFun value j
    · exact jets a (Nat.pos_of_ne_zero a0) ha j
  have chain := realJet_comp_eq_of_complexJets smoothΦ smoothΨ outer all
  have line : Continuous fun w : ℝ => (u : ℂ) + Complex.I * w :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have near : ∀ᶠ w : ℝ in 𝓝 v, (u : ℂ) + Complex.I * (w : ℂ) ∈ V :=
    line.continuousAt.preimage_mem_nhds (openV.mem_nhds inV)
  have agree : (fun w : ℝ => g (Ψ ((u : ℂ) + Complex.I * w))) =ᶠ[𝓝 v]
      fun w : ℝ => D ((u : ℂ) + Complex.I * w) :=
    near.mono fun w hw => (represented _ hw).2
  intro a ha
  rw [chain a ha, realJet_congr_nhds agree a]

#print axioms contDiffAt_vertical_of_analyticAt_pi
#print axioms realJet_represented_eq
#print axioms realJet_represented_eq_of_le

end Hilbert16.CleanRoom
