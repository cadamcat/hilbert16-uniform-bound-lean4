import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # Support of a retained derivative term at the original cutoff

Source: 03-separation.tex:91–112,174–205 and 04-calculus.tex:356–402,407–429.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W S : PacketRequest m n k b} {C : PacketCore Tag F n b} {V : PacketAtlas Tag F n b}
  {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E}

/-- A term active on the selected subregion is supported at the original
evaluation of the same mechanism. Source: 04-calculus.tex:407–429. -/
theorem derivativeTerm_region {i : ι} {sign : Bool} {j : Fin m}
    {M : SourceMechanism C j} {D : Set ℂ} (s : PacketSourceIndex B.toUniformPacketBounds)
    (hi : s.member = i) (hs : s.sign = sign) (hj : s.band = j)
    (hm : HEq M s.term.mechanism) (ha : D ⊆ s.active) :
    D ⊆ M.region (E i) sign := by
  subst i sign j
  rw [eq_of_heq hm]
  exact fun _ hz => s.term.support (Function.mem_support.mpr (ha hz).2)

/-- The origin recorded with the source factors pays the support condition
on the selected occurrence. Source: 04-calculus.tex:356–402,407–429. -/
theorem derivativeTerm_paid {L : ∀ i, TailEvalOn S V (E i)}
    {TB : TailLabelBoundsOn S V A E B L} {theta : ℝ} (h : TailSourceFactorOutput B TB theta)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : S.RequestedMainLabel sign ⟨j.castSucc, α⟩) (w : List (ComplexDerivativeSlot (n+k)))
    (hw : w ∈ S.derivatives) (d : DefectDirection (n+k)) (q : Fin (TB.sources i sign j α ha w hw d).count) :
    (TB.sources i sign j α ha w hw d).active q ⊆
      ((TB.sources i sign j α ha w hw d).source q).mechanism.region (E i) sign := by
  obtain ⟨s, hi, hs, hj, hm, _, _, _, hact⟩ := h.sources_retained i sign j α ha w hw d q
  exact derivativeTerm_region (B := B) s hi hs hj hm hact

variable {T : PacketTest F n b W} {P : PacketEvaluation C T} {L : TailEvalOn S V P}
  {sign : Bool} {j : Fin m} {α : Space j.val} {w : List (ComplexDerivativeSlot (n+k))}
  {d : DefectDirection (n+k)} {H : RateThreshold m}

/-- Restrict to the actual use before returning from the local cutoff to
the packet cutoff. Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
def derivativeTerm (D : TailSourcesOn L sign j α w d H) (q : Fin D.count)
    (paid : D.active q ⊆ (D.source q).mechanism.region P sign) : PacketSource P sign j H :=
  let Z := (T.onTail S L.room).mainRegion S H sign j α
  let s := sourceOnUse Z (D.source q)
  { mechanism := s.mechanism
    value := s.value
    support := fun _ hz => paid (sourceOnUse_active Z (D.source q) (Function.mem_support.mp hz))
    cost := s.cost
    costLower := s.costLower
    costLower_positive := s.costLower_positive
    cost_comparison := s.cost_comparison
    cost_positive := s.cost_positive
    prefactor := s.prefactor
    prefactor_positive := s.prefactor_positive
    precision := s.precision
    precision_positive := s.precision_positive
    estimate := s.estimate }

/-- The restriction preserves the sum at each requested point.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–415. -/
theorem derivativeTerm_value (D : TailSourcesOn L sign j α w d H) (q : Fin D.count)
    (paid : D.active q ⊆ (D.source q).mechanism.region P sign) {z : ℂ}
    (hz : z ∈ (T.onTail S L.room).mainRegion S H sign j α) :
    (derivativeTerm D q paid).value z = (D.source q).value z :=
  sourceOnUse_value _ (D.source q) hz

/-- Only originally active points survive. Source: 04-calculus.tex:407–429. -/
theorem derivativeTerm_active (D : TailSourcesOn L sign j α w d H) (q : Fin D.count)
    (paid : D.active q ⊆ (D.source q).mechanism.region P sign) {z : ℂ}
    (hv : (derivativeTerm D q paid).value z ≠ 0) : z ∈ D.active q :=
  sourceOnUse_active ((T.onTail S L.room).mainRegion S H sign j α) (D.source q) hv

end Hilbert16.IndependentDerivatives
