import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.MatchedNormalizationRead
import Hilbert16.CleanRoom.Tools.PhysicalTracks
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The leading charge of a block read through two starts

A block retested from the original chart and replayed on an admitted
chart reads its scales through two starts. Both carry every exponential
monomial of the original chart to the selected anchors, so the single
inverse leading monomial of the replayed block is the original leading
size on the composite clock. Its charge is then paid by every unit rate
a power of which lies below the leading size.
Source: `05-elimination.tex:264–281,419–423,636–659,870–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two starts carry every exponential monomial of the original chart
to the anchors of the second chart on the composite clock. -/
theorem Retention.Starts.monomial_twice {X W J : Endpoint source} {q : Retention X W}
    {p : Retention W J} {s t : ℕ → ℕ} (hq : q.Starts s) (hp : p.Starts t) (γ : Space X.m) :
    ∀ᶠ c in atTop, Real.exp (-(∑ v, γ v * J.field.scale (J.anchors.point c) (p.node (q.node v)))) =
      Real.exp (-(∑ v, γ v * X.field.scale (X.anchors.point (s (t c))) v)) := by
  have first := hq.formula_samples (.monomial γ)
  have second := hp.formula_samples (q.raise (.monomial γ))
  filter_upwards [second,hp.cofinal_clock.eventually first] with c e₂ e₁
  have e := e₂.trans e₁
  simp only [Function.comp_apply,Retention.raise,PacketFormula.map,StageHistory.value,PacketFormula.value,
    PacketFormula.eval] at e
  simp only [extendScaleCoefficient_sum] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- A structural segment read through two starts, which keeps its
anchors and whose literal factors are the extended inverse leading
monomial, pays its charges at every unit rate a power of which lies below
the original leading size on its clock. -/
theorem Segment.leading_charges_of_starts {X W J E : Endpoint source} (G : Segment X J E)
    {q : Retention X W} {p : Retention W J} {s t : ℕ → ℕ} (hq : q.Starts s) (hp : p.Starts t)
    (node : ∀ v, G.retention.node v = p.node (q.node v)) (clock : G.clock = s ∘ t)
    (kept : J.AnchorsKept E G.earlier) (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (literal : ∀ γ ∈ G.literalFactors,
      γ = -extendScaleCoefficient G.retention.node (exponentCoordinates X.m (X.firstExponent i nz)))
    (ρ : ℕ → ℝ) (unit : ∀ᶠ c in atTop, 0 < ρ c ∧ ρ c ≤ 1)
    (lower : ∃ K : ℕ, ∀ᶠ c in atTop, ρ c ^ K ≤ X.leadingSize i nz (G.clock c)) :
    G.chargesAtHits ρ := by
  let γ₀ := exponentCoordinates X.m (X.firstExponent i nz)
  have cofinal := (Endpoint.indexAt_strictMono G.earlier).tendsto_atTop
  have lead : ∀ᶠ a in atTop, Factors.exponential (extendScaleCoefficient G.retention.node γ₀)
      (J.field.scale (G.atStart (E.anchors.point a))) = X.leadingSize i nz (G.index a) := by
    filter_upwards [kept,cofinal.eventually (hq.monomial_twice hp γ₀)] with a hk hm
    change Real.exp (-(∑ v, extendScaleCoefficient G.retention.node γ₀ v *
      J.field.scale (J.inputAt E G.earlier (E.anchors.point a)) v)) =
        X.leadingSize i nz (G.clock (J.indexAt E G.earlier a))
    rw [extendScaleCoefficient_sum,hk,clock]
    simp only [node,Function.comp_apply]
    exact hm
  apply G.charges_from_literals ρ (cofinal.eventually unit)
  · intro γ mem
    obtain rfl := literal γ mem
    obtain ⟨K,power⟩ := lower
    refine ⟨K,?_⟩
    filter_upwards [cofinal.eventually power,lead] with a ha hl
    change (G.hitScale ρ a)^K ≤ Factors.exponential (-(-extendScaleCoefficient G.retention.node γ₀))
      (J.field.scale (G.atStart (E.anchors.point a)))
    rw [neg_neg,hl]
    exact ha
  · intro c mem γ charge
    have hc := structural c mem
    cases c <;> simp_all [Change.Structural,Factors.widthCosts]

#print axioms Retention.Starts.monomial_twice
#print axioms Segment.leading_charges_of_starts

end Hilbert16.CleanRoom
