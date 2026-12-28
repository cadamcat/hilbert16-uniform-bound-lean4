import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.MatchedNormalizationRead
import Hilbert16.CleanRoom.Tools.ReplayInventoryModerate
import Hilbert16.CleanRoom.Tools.ReplayedLeadingCharges
import Hilbert16.FlagSequences.ExponentTransport
/-! # A charge carried through a start to kept anchors

A start carries every exponential monomial of the old chart to the anchors of
the new chart, on the node map, at the clock of the start. So a factor moderate
at the old scales along some points is moderate, on the node map, at any points
of the new chart which are eventually its anchors, once the old anchors on the
clock are those points of the old chart.
Source: `05-elimination.tex:69–83,118–131,233–281,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A start carries every exponential monomial of the old chart to the anchors
of the new chart on its clock. -/
theorem Retention.Starts.monomial_once {X J : Endpoint source} {p : Retention X J} {s : ℕ → ℕ}
    (hp : p.Starts s) (γ : Space X.m) :
    ∀ᶠ c in atTop, Real.exp (-(∑ v, γ v * J.field.scale (J.anchors.point c) (p.node v))) =
      Real.exp (-(∑ v, γ v * X.field.scale (X.anchors.point (s c)) v)) := by
  filter_upwards [hp.formula_samples (.monomial γ)] with c e
  simp only [Function.comp_apply, Retention.raise, PacketFormula.map, StageHistory.value, PacketFormula.value,
    PacketFormula.eval] at e
  simp only [extendScaleCoefficient_sum] at e
  exact e

/-- A moderate factor stays moderate for any factor with the same exponential
at matched points. -/
theorem Factors.moderate.transport_exp {m M : ℕ} {ν : Space m} {γ : Space M} {sc : ℕ → Space m}
    {sc' : ℕ → Space M} {ρ : ℕ → ℝ} {σ : ℕ → ℕ} (h : Factors.moderate ν sc ρ)
    (hσ : Tendsto σ atTop atTop)
    (same : ∀ᶠ a in atTop, Real.exp (-(∑ j, γ j * sc' a j)) = Real.exp (-(∑ i, ν i * sc (σ a) i))) :
    Factors.moderate γ sc' (ρ ∘ σ) := by
  obtain ⟨N, ev⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [hσ.eventually ev, same] with a old hs
  show (ρ (σ a)) ^ N ≤ Real.exp (-(∑ j, γ j * sc' a j)) ∧
    (ρ (σ a)) ^ N ≤ (Real.exp (-(∑ j, γ j * sc' a j)))⁻¹
  rw [hs]
  exact old

/-- A factor moderate at old scales is moderate, on the node map of a start,
at points of the new chart which are eventually its anchors, once the old
anchors on the clock carry the old scales. -/
theorem Retention.Starts.charge_transport {J J₁ : Endpoint source} {p : Retention J J₁} {s : ℕ → ℕ}
    (hp : p.Starts s) {ν : Space J.m} {sc : ℕ → Space J.m} {ρ : ℕ → ℝ} (paid : Factors.moderate ν sc ρ)
    {κ σ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hσ : Tendsto σ atTop atTop)
    {pt : ℕ → Space (J₁.n + J₁.k)} (kept : ∀ᶠ a in atTop, pt a = J₁.anchors.point (κ a))
    (matched : ∀ᶠ a in atTop, J.field.scale (J.anchors.point (s (κ a))) = sc (σ a)) :
    Factors.moderate (extendScaleCoefficient p.node ν) (fun a => J₁.field.scale (pt a)) (ρ ∘ σ) := by
  apply paid.transport_exp hσ
  filter_upwards [hκ.eventually (hp.monomial_once ν), kept, matched] with a e hk hm
  rw [hk, extendScaleCoefficient_sum, e, hm]

#print axioms Retention.Starts.monomial_once
#print axioms Factors.moderate.transport_exp
#print axioms Retention.Starts.charge_transport

end Hilbert16.CleanRoom
