import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedMultiplier
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.JetProduct
/-! # Multipliers in a differentiated convolution

Source: 04-calculus.tex:245–268,356–402,407–429.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.Retest Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S W : PacketRequest m n k b}
  {V V' : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {M : ∀ i, TailEvalOn S V' (E i)}
  {B : DifferentiatedPacketBounds A E}

/-- A jet multiplying an active defect is needed only for a pair of prefixes
in the requested convolution and a positional split of its derivative word.
Source: 04-calculus.tex:245–268,356–402,407–415. -/
def ProductJetAt (A : ControlledPacketTests F b W ι)
    (V V' : PacketAtlas Tag F n b) (P : PacketRequest m n k b)
    (i : ι) (sign : Bool) (j : Fin m) (α β : Space j.val)
    (u v : List (ComplexDerivativeSlot (n+k))) (z : ℂ) : Prop :=
  ∃ (μ : Space j.val) (w : List (ComplexDerivativeSlot (n+k))),
    (A.test i).MainDemandAt P sign ⟨j.castSucc, μ⟩ z ∧ w ∈ P.derivatives ∧
    (α, β) ∈ prodFiber V V' sign j.castSucc μ ∧ (u, v) ∈ derivativePartitions w

/-- At the indicated uses, the second factor can multiply a source of
the first at any fixed smaller positive precision. The constant and
threshold precede the choice of member, source term and point.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
def TailMultiplierControl (X : TailLabelBoundsOn R V A E B L)
    (Y : TailLabelBoundsOn S V' A E B M)
    (used : ι → Bool → ∀ j : Fin m, Space j.val → Space j.val →
      List (ComplexDerivativeSlot (n+k)) → List (ComplexDerivativeSlot (n+k)) → ℂ → Prop) :
    Prop :=
  ∀ keep : ℝ, 0 < keep → keep < 1 →
    ∃ K : ℝ, ∃ G : RateThreshold m, 0 ≤ K ∧
      (∀ e ∈ G.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j α ha word hw dir (q : Fin (X.sources i sign j α ha word hw dir).count)
        β, ∀ w ∈ S.derivatives, ∀ D : Set ℂ,
        D ⊆ ((A.test i).onTail R (L i).room).mainRegion R X.threshold sign j α →
        D ⊆ ((A.test i).onTail S (M i).room).mainRegion S Y.threshold sign j β →
        (∀ z ∈ D, G.Ready (A.test i).path z.re) →
        (∀ z ∈ D, used i sign j α β word w z) →
        SourceMultiplierBound
          (sourceOnUse D ((X.sources i sign j α ha word hw dir).source q))
          (((M i).raw sign ⟨j.castSucc, β⟩).jet w) keep K

/-- A selected source has the required multiplier estimate on any
specified subcollection of its uses. Source: 04-calculus.tex:407–429. -/
theorem TailSourceFactorOutput.multiplier_control
    {X : TailLabelBoundsOn R V A E B L} {θ : ℝ} (origin : TailSourceFactorOutput B X θ)
    (Y : TailLabelBoundsOn S V' A E B M) (used) : TailMultiplierControl X Y used := by
  intro keep _ hk
  obtain ⟨K, G, hK, hexpr, h⟩ := origin.multiplier_bounds Y hk
  exact ⟨K, G, hK, hexpr, fun i sign j α ha word hw dir q β w hw' D dl dr ready _ =>
    h i sign j α ha word hw dir q β w hw' D dl dr ready⟩

/-- A bounded multiplying jet incurs only a common additive constant in
the logarithmic estimate. Source: 04-calculus.tex:407–415,425–429. -/
theorem tailMultiplierControl_of_bounded
    (X : TailLabelBoundsOn R V A E B L) (Y : TailLabelBoundsOn S V' A E B M)
    (used) {K : ℝ} (hK : 0 ≤ K)
    (bounded : ∀ i sign (j : Fin m) (β : Space j.val) w z,
      logPlusNorm (((M i).raw sign ⟨j.castSucc, β⟩).jet w z) ≤ K) :
    TailMultiplierControl X Y used := by
  intro keep _ hk
  refine ⟨K, ⟨[]⟩, hK, ?_, ?_⟩
  · intro e he
    cases he
  intro i sign j α ha word hw dir q β w _ D _ _ _ _ z hz hr hv
  let s := sourceOnUse D ((X.sources i sign j α ha word hw dir).source q)
  exact (bounded i sign j β w z).trans (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hk.le) s.precision_positive.le)
      (s.cost_positive z hz hr hv).le))

/-- The two costs used by the product rule for this one convolution.
Source: 04-calculus.tex:245–268,407–429. -/
def ProductMultiplierControl (P : PacketRequest m n k b)
    (X : TailLabelBoundsOn R V A E B L) (Y : TailLabelBoundsOn S V' A E B M) : Prop :=
  TailMultiplierControl X Y (ProductJetAt A V V' P) ∧
    TailMultiplierControl Y X
      (fun i sign j β α v u z => ProductJetAt A V V' P i sign j α β u v z)

/-- The selected bounds of the two operands pay both terms of the
Leibniz formula on their common region. Source: 04-calculus.tex:407–429. -/
theorem productMultiplierControl_of_origins (P : PacketRequest m n k b)
    {X : TailLabelBoundsOn R V A E B L} {Y : TailLabelBoundsOn S V' A E B M}
    {θ θ' : ℝ} (hx : TailSourceFactorOutput B X θ) (hy : TailSourceFactorOutput B Y θ') :
    ProductMultiplierControl P X Y :=
  ⟨hx.multiplier_control Y _, hy.multiplier_control X _⟩

end Hilbert16.IndependentDerivatives
