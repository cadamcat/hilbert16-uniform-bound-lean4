import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedNormalizationJet
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Supported sources of the displayed monomial inherited from its base

The displayed core keeps the backgrounds, background atlases and cutoffs of
the base packet, and its evaluation keeps their base evaluations. A supported
source of a base background defect is therefore a supported source of the
same displayed background defect, with the same mechanism, value, cost and
precision, after strengthening the numerical threshold.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The same cutoff or join mechanism, read in the displayed core. -/
def displayedMechanism (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) {j : Fin m} :
    SourceMechanism C j → SourceMechanism (displayedCore F C γ scaleCoeff scaleRep) j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i h => .join i h

theorem displayedMechanism_joinIndex (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) {j : Fin m}
    (μ : SourceMechanism C j) :
    (displayedMechanism F C γ scaleCoeff scaleRep μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem displayedMechanism_region (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (sign : Bool) {j : Fin m}
    (μ : SourceMechanism C j) :
    (displayedMechanism F C γ scaleCoeff scaleRep μ).region
        (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E) sign =
      μ.region E sign := by
  cases μ with
  | cutoff => rfl
  | join i _ =>
    change ((T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).geometry.room sign i).collar = _
    rw [T.weaken_room_of_backstep (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ) rfl]
    rfl

theorem displayedMechanism_baseline (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (sign : Bool) {j : Fin m} (μ : SourceMechanism C j) :
    (displayedMechanism F C γ scaleCoeff scaleRep μ).baseline sign
        (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)) =
      μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i h => rfl

/-- A base source of the band, read as a displayed source under any threshold
whose readiness implies the base readiness. -/
def displayedSourceOfBase (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (s : PacketSource E sign j H) :
    PacketSource (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E) sign j H' where
  mechanism := displayedMechanism F C γ scaleCoeff scaleRep s.mechanism
  value := s.value
  support := by
    rw [displayedMechanism_region]
    exact s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => by
    rw [displayedMechanism_baseline F C γ scaleCoeff scaleRep hRQ]
    exact s.cost_comparison z (T.weaken_domain_subset
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ) hz) (hready _ hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z (T.weaken_domain_subset
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ) hz) (hready _ hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z (T.weaken_domain_subset
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ) hz) (hready _ hr)

/-- The base atom of a non-raw displayed atom. -/
theorem displayedToBaseAtom_evaluation_background (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect (((PacketAtom.background sign j l :
        PacketAtom (displayedCore F C γ scaleCoeff scaleRep))).evaluation
          (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E)) word direction =
      liftedDefect ((PacketAtom.background sign j l : PacketAtom C).evaluation E)
        word direction := by
  cases direction <;> rfl

theorem displayedToBaseAtom_evaluation_backgroundRaw (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (l : Fin m) (sign : Bool)
    (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect (((PacketAtom.backgroundRaw l sign α :
        PacketAtom (displayedCore F C γ scaleCoeff scaleRep))).evaluation
          (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E)) word direction =
      liftedDefect ((PacketAtom.backgroundRaw l sign α : PacketAtom C).evaluation E)
        word direction := by
  cases direction <;> rfl

/-- A base decomposition of a background or background-raw defect is a
displayed decomposition of the same defect, term by term, where
the displayed occurrence requests the same base atom.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:101–127,407–415. -/
def displayedDecompositionOfBase (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {a : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)} {a₀ : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (hdomain : (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).sourceRegion
      H' sign j a ⊆ a.domain (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E))
    (huse : ∀ z, (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).SourceDemandAt
      a z → T.SourceDemandAt a₀ z)
    (hdefect : liftedDefect (a.evaluation (displayedEvaluationOfBase F C γ scaleCoeff scaleRep
      hRQ E)) word direction = liftedDefect (a₀.evaluation E) word direction)
    (S : SourceDecomposition E sign j a₀ word direction H) :
    SourceDecomposition (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E)
      sign j a word direction H' where
  count := S.count
  source := fun q => displayedSourceOfBase F C γ scaleCoeff scaleRep hRQ E hready (S.source q)
  atom_domain := hdomain
  exact_sum := fun z hz => by
    rw [hdefect]
    exact S.exact_sum z ⟨⟨T.ownerRegion_weaken_subset
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ) sign j .band hz.1.1,
      hz.1.2.1, hready _ hz.1.2.2⟩, huse z hz.2⟩
  root_count := S.root_count

theorem displayedDecompositionOfBase_count (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {a : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)} {a₀ : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (hdomain : (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).sourceRegion
      H' sign j a ⊆ a.domain (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E))
    (huse : ∀ z, (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).SourceDemandAt
      a z → T.SourceDemandAt a₀ z)
    (hdefect : liftedDefect (a.evaluation (displayedEvaluationOfBase F C γ scaleCoeff scaleRep
      hRQ E)) word direction = liftedDefect (a₀.evaluation E) word direction)
    (S : SourceDecomposition E sign j a₀ word direction H) :
    (displayedDecompositionOfBase F C γ scaleCoeff scaleRep hRQ E hready hdomain huse hdefect S).count =
      S.count := rfl

#print axioms displayedSourceOfBase
#print axioms displayedDecompositionOfBase

/-- A supported source keeps its bounds under a stronger numerical threshold. -/
def strengthenSource {C' : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} {E : PacketEvaluation C' T} {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (s : PacketSource E sign j H) : PacketSource E sign j H' :=
  { s with
    cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hready _ hr) hv
    cost_positive := fun z hz hr hv => s.cost_positive z hz (hready _ hr) hv
    estimate := fun z hz hr => s.estimate z hz (hready _ hr) }

/-- A source decomposition keeps its terms under a stronger numerical threshold. -/
def strengthenDecomposition {C' : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} {E : PacketEvaluation C' T} {sign : Bool} {j : Fin m}
    {a : PacketAtom C'} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (S : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition E sign j a word direction H' where
  count := S.count
  source := fun q => strengthenSource hready (S.source q)
  atom_domain := fun _ hz =>
    S.atom_domain ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩
  exact_sum := fun z hz =>
    S.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩
  root_count := S.root_count

/-- The empty decomposition of a vanishing defect. -/
def emptyDecomposition {C' : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} {E : PacketEvaluation C' T} {sign : Bool} {j : Fin m}
    {a : PacketAtom C'} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (hdomain : T.sourceRegion H sign j a ⊆ a.domain E)
    (hzero : ∀ z ∈ T.sourceRegion H sign j a,
      liftedDefect (a.evaluation E) word direction z = 0) :
    SourceDecomposition E sign j a word direction H where
  count := 0
  source := Fin.elim0
  atom_domain := hdomain
  exact_sum := fun z hz => by
    rw [hzero z hz]
    simp
  root_count := fun _ => rfl

/-- A requested non-raw displayed atom is the same requested base atom. -/
theorem displayedRequested_background (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} {sign : Bool} {j : Fin m} {s : Bool} {j' l : Fin m}
    (ha : RequestedSourceObject (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j
      (PacketAtom.background s j' l : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))) :
    RequestedSourceObject Q sign j (PacketAtom.background s j' l : PacketAtom C) := by
  rcases ha with ⟨_, h, _⟩ | ⟨l', h⟩ | ⟨_, _, h, _⟩
  · cases h
  · cases h
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases h

theorem displayedRequested_backgroundRaw (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {sign : Bool} {j : Fin m} {l : Fin m} {s : Bool} {α : PacketLabel m}
    (ha : RequestedSourceObject (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j
      (PacketAtom.backgroundRaw l s α : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))) :
    RequestedSourceObject Q sign j (PacketAtom.backgroundRaw l s α : PacketAtom C) := by
  have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ
  rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨l', α', h, ⟨u, hu, hs, hb, hlab⟩⟩
  · cases h
  · cases h
  · cases h
    exact Or.inr (Or.inr ⟨_, _, rfl, ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hlab⟩⟩)

theorem displayedRequested_not_logarithm (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {W : PacketRequest m n k b} {sign : Bool} {j : Fin m} {s : Bool} {j' l : Fin m}
    (ha : RequestedSourceObject W sign j
      (PacketAtom.logarithm s j' l : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))) :
    False := by
  rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> cases h

theorem displayedRequested_not_cutoff (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {W : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {c : (displayedCore F C γ scaleCoeff scaleRep).Cutoff}
    (ha : RequestedSourceObject W sign j
      (PacketAtom.cutoff c : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))) :
    False := by
  rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> cases h

section Output

variable (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  {ι : Type} (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))

/-- Numerical losses of one fixed displayed source term, on its original
active set and an additional loss cut. Cost largeness includes join sources;
the join weight and precision reserve are fixed before the loss level.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
structure DisplayedTermLosses (i : ι) {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (atom : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))
    (s : PacketSource (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      sign j H)
    (epsilon lossConstant joinWeight joinReserve : ℝ) (cut : RateThreshold m) : Prop where
  cost_large : ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom → cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → 1 ≤ epsilon * s.cost z
  raw_loss : s.mechanism.joinIndex = none → ∀ sign' α',
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
    (A_base.test i).MainLossDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign' α' z →
    z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).lossDomain sign' α' →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
        sign' α').jet word z) ≤ epsilon * s.cost z + lossConstant
  background_raw_loss : s.mechanism.joinIndex = none → ∀ sign' (j' : Fin m) (α' : Space j'.val) l,
    RequestedBackgroundLabel (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign' j' α' l →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
    (A_base.test i).BackgroundDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      l sign' ⟨j'.castSucc, α'⟩ z →
    z ∈ (E_base i).backgroundRawDomain l sign' ⟨j'.castSucc, α'⟩ →
      logPlusNorm (((E_base i).backgroundRaw l sign' ⟨j'.castSucc, α'⟩).jet word z) ≤
        epsilon * s.cost z + lossConstant
  background_loss : s.mechanism.joinIndex = none → ∀ l word,
    word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives → ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      logPlusNorm (((E_base i).background sign j l).jet word z) ≤ epsilon * s.cost z + lossConstant
  rule_loss : ∀ c r hr hd hl cos hc,
    s.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      logPlusNorm (((E_base i).cutoff c).jet word z) ≤ epsilon * s.cost z + lossConstant
  normalization_loss : s.mechanism.joinIndex = none → ∀ r
    (hr : r ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).normalizations), r.band = j →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      logPlusNorm ((displayedNormalization F C γ scaleCoeff scaleRep R ι
        (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
        (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        i sign r hr).jet word z) ≤ epsilon * s.cost z + lossConstant
  join_room : ∀ j', s.mechanism.joinIndex = some j' →
    joinWeight * (A_base.test i).geometry.constant * (A_base.test i).geometry.epsilon j' ≤
      joinReserve * (s.precision * s.costLower)
  join_normalization_loss : ∀ j', s.mechanism.joinIndex = some j' → ∀ r
    (hr : r ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).normalizations), r.band = j' →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → z ∈ ((A_base.test i).geometry.room sign j').collar →
      logPlusNorm ((displayedNormalization F C γ scaleCoeff scaleRep R ι
        (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
        (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        i sign r hr).jet word z) ≤
        joinWeight * (((A_base.test i).geometry.determination sign j').scale j' z).re +
          epsilon * (A_base.test i).path.joinCost j' z.re + lossConstant
  later_join_normalization_loss : ∀ j', s.mechanism.joinIndex = some j' → ∀ r
    (hr : r ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).normalizations), j' < r.band →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → z ∈ ((A_base.test i).geometry.room sign r.band).domain →
      logPlusNorm ((displayedNormalization F C γ scaleCoeff scaleRep R ι
        (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
        (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        i sign r hr).jet word z) ≤
        epsilon * (A_base.test i).path.joinCost j' z.re + lossConstant
  scale_loss : s.mechanism.joinIndex = none → ∀ sign' (j' l : Fin m), j' ≤ l → ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → z ∈ ((A_base.test i).geometry.room sign' j').domain →
      |(((A_base.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((A_base.test i).geometry.determination sign' j').scale l z) ≤
        epsilon * s.cost z + lossConstant
  join_factor_loss : ∀ j', s.mechanism.joinIndex = some j' → ∀ z,
    z ∈ ((A_base.test i).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      JoinFactorsBoundedAt
        (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
        (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) i j' z
        (epsilon * (A_base.test i).path.joinCost j' z.re + lossConstant)

/-- The source decompositions of the displayed bounds: base decompositions for
background and background-raw atoms, and the given raw decompositions.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,407–452. -/
def displayedOutputSources (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_raw : RateThreshold m)
    (rawSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
      RequestedSourceObject (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j
        (PacketAtom.raw s α : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)) →
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
      ∀ direction : DefectDirection (n + k),
      SourceDecomposition (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        sign j (PacketAtom.raw s α) word direction H_raw)
    (T_out : RateThreshold m)
    (hready_base : ∀ i u, T_out.Ready (A_base.test i).path u →
      B_base.threshold.Ready (A_base.test i).path u)
    (hready_raw : ∀ i u, T_out.Ready (A_base.test i).path u → H_raw.Ready (A_base.test i).path u)
    (i : ι) (sign : Bool) (j : Fin m) :
    ∀ (a : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)),
      RequestedSourceObject (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j a →
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
      ∀ direction : DefectDirection (n + k),
      SourceDecomposition (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        sign j a word direction T_out
  | .raw s α, ha, word, hw, direction =>
      strengthenDecomposition (hready_raw i) (rawSources i sign j s α ha word hw direction)
  | .background s j' l, ha, word, hw, direction =>
      displayedDecompositionOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
        (a₀ := (.background s j' l)) (hready_base i)
        (displayedRequestedSourceDomain F C γ scaleCoeff scaleRep R
          (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) sign j _ ha
          (H := T_out) (fun z hz => displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep h_src
            (E_base i) (B_base.coverage i z ⟨hz.1, hready_base i _ hz.2⟩)))
        (fun _ _ => trivial)
        (displayedToBaseAtom_evaluation_background F C γ scaleCoeff scaleRep h_src (E_base i)
          s j' l word direction)
        (B_base.sources i sign j (.background s j' l)
          (displayedRequested_background F C γ scaleCoeff scaleRep ha) word
          ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw)
          direction)
  | .backgroundRaw l s α, ha, word, hw, direction =>
      displayedDecompositionOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
        (a₀ := (.backgroundRaw l s α)) (hready_base i)
        (displayedRequestedSourceDomain F C γ scaleCoeff scaleRep R
          (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) sign j _ ha
          (H := T_out) (fun z hz => displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep h_src
            (E_base i) (B_base.coverage i z ⟨hz.1, hready_base i _ hz.2⟩)))
        (by
          intro z demand
          obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := demand
          exact ⟨v, h_src.2.2.2.1 v hv, hs, hb, he, ho,
            (A_base.test i).ownerRegion_weaken_subset
              (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) _ _ _ hz⟩)
        (displayedToBaseAtom_evaluation_backgroundRaw F C γ scaleCoeff scaleRep h_src (E_base i)
          l s α word direction)
        (B_base.sources i sign j (.backgroundRaw l s α)
          (displayedRequested_backgroundRaw F C γ scaleCoeff scaleRep h_src ha) word
          ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw)
          direction)
  | .logarithm _ _ _, ha, _, _, _ =>
      (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
  | .cutoff _, ha, _, _, _ =>
      (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim

end Output

#print axioms strengthenDecomposition
#print axioms displayedOutputSources

/-- Join costs are positive on every band room. -/
theorem joinCost_pos_of_room {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (j l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    0 < T.path.joinCost l z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hlog := T.geometry.reference_positive sign j l z.re hstart
  have hrate := (T.geometry.real_rate_bounds sign j l z.re hstart).1
  have hrate_pos : 0 < T.path.rate l z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
  exact div_pos (Real.exp_pos _) hrate_pos

section OutputLosses

variable (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  {ι : Type} (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))

/-- Loss conditions survive a stronger threshold. -/
theorem DisplayedTermLosses.strengthen {i : ι} {sign : Bool} {j : Fin m}
    {atom : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)}
    {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready (A_base.test i).path u → H.Ready (A_base.test i).path u)
    {s : PacketSource (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      sign j H} {epsilon lossConstant joinWeight joinReserve : ℝ} {cut : RateThreshold m}
    (L : DisplayedTermLosses F C γ scaleCoeff scaleRep h_src A_base E_base i atom s epsilon lossConstant
      joinWeight joinReserve cut) :
    DisplayedTermLosses F C γ scaleCoeff scaleRep h_src A_base E_base i atom
      (strengthenSource (H := H) (H' := H') hready s) epsilon lossConstant joinWeight joinReserve cut where
  cost_large := fun z hz hcut hv => L.cost_large z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  raw_loss := fun hn sign' α' word hw z hz hcut hv hd hzD =>
    L.raw_loss hn sign' α' word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd hzD
  background_raw_loss := fun hn sign' j' α' l hreq word hw z hz hcut hv hd hzD =>
    L.background_raw_loss hn sign' j' α' l hreq word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd hzD
  background_loss := fun hn l word hw z hz hcut hv =>
    L.background_loss hn l word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  rule_loss := fun c r hr' hd hl cos hc hm word hw z hz hcut hv =>
    L.rule_loss c r hr' hd hl cos hc hm word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  normalization_loss := fun hn r hr' hb word hw z hz hcut hv =>
    L.normalization_loss hn r hr' hb word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  join_room := L.join_room
  join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hc =>
    L.join_normalization_loss j' hj r hr' hb word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hc
  later_join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hd =>
    L.later_join_normalization_loss j' hj r hr' hb word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd
  scale_loss := fun hn sign' j' l hjl z hz hcut hv hd =>
    L.scale_loss hn sign' j' l hjl z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd
  join_factor_loss := fun j' hj z hz hcut hv => L.join_factor_loss j' hj z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv

theorem displayedMechanism_eq_cutoff {j : Fin m} {μ : SourceMechanism C j}
    {c : C.Cutoff} {r : Fin m} {hr : r < j} {hd : r ∉ Set.range F.freeNode}
    {hl : ∀ l, l < j → F.coefficient r l = 0} {cos : Option (Fin m)}
    {hc : ∀ l, cos = some l → j ≤ l}
    (h : displayedMechanism F C γ scaleCoeff scaleRep μ =
      (SourceMechanism.cutoff c r hr hd hl cos hc :
        SourceMechanism (displayedCore F C γ scaleCoeff scaleRep) j)) :
    μ = SourceMechanism.cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' =>
    simp only [displayedMechanism] at h
    cases h
    rfl
  | join i hi => cases h

/-- A base source term keeps all its loss conditions in the displayed bounds,
once the displayed raws have logarithmic size `o(U)` on its active set.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
theorem displayedTermLosses_ofBase (B_base : DifferentiatedPacketBounds A_base E_base)
    {eta c epsilon lossConstant : ℝ} {cut : RateThreshold m}
    (hbase : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    (hloss : eta ≤ epsilon) (hconst : c ≤ lossConstant)
    (joinReserve : ℝ) (hreserve : B_base.joinReserve ≤ joinReserve)
    (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
    (atom : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))
    (used : ∀ z, ((A_base.test s_b.member).weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src)).SourceDemandAt atom z →
        (A_base.test s_b.member).SourceDemandAt s_b.atom z)
    (hraw : s_b.term.mechanism.joinIndex = none → ∀ sign' α',
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z ∈ s_b.active,
      cut.Ready (A_base.test s_b.member).path z.re →
      (A_base.test s_b.member).MainLossDemandAt
        (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign' α' z →
      z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base s_b.member)).lossDomain
        sign' α' →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
        (E_base s_b.member)).raw sign' α').jet word z) ≤
          epsilon * s_b.term.cost z + lossConstant)
    (hjoinraw : ∀ j', s_b.term.mechanism.joinIndex = some j' → ∀ z ∈ s_b.active,
      cut.Ready (A_base.test s_b.member).path z.re →
      JoinFactorsBoundedAt
        (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
        (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        s_b.member j' z (epsilon * (A_base.test s_b.member).path.joinCost j' z.re + lossConstant))
    {H' : RateThreshold m}
    (hready : ∀ u, H'.Ready (A_base.test s_b.member).path u →
      B_base.threshold.Ready (A_base.test s_b.member).path u) :
    DisplayedTermLosses F C γ scaleCoeff scaleRep h_src A_base E_base s_b.member atom
      (displayedSourceOfBase F C γ scaleCoeff scaleRep h_src (E_base s_b.member) hready s_b.term)
      epsilon lossConstant B_base.joinWeight joinReserve cut := by
  have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  have hact : ∀ z, z ∈ ((A_base.test s_b.member).weaken hWQ).sourceRegion
      H' s_b.sign s_b.band atom → s_b.term.value z ≠ 0 → z ∈ s_b.active :=
    fun z hz hv => ⟨⟨⟨(A_base.test s_b.member).ownerRegion_weaken_subset hWQ _ _ .band hz.1.1,
        hz.1.2.1, hready _ hz.1.2.2⟩, used z hz.2⟩, hv⟩
  have hcost : ∀ z, z ∈ ((A_base.test s_b.member).weaken hWQ).sourceRegion
      H' s_b.sign s_b.band atom → s_b.term.value z ≠ 0 →
      0 ≤ s_b.term.cost z :=
    fun z hz hv => (s_b.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active (hact z hz hv)) (hready _ hz.1.2.2) hv).le
  have hmono : ∀ z, z ∈ ((A_base.test s_b.member).weaken hWQ).sourceRegion
      H' s_b.sign s_b.band atom → s_b.term.value z ≠ 0 →
      eta * s_b.term.cost z + c ≤
        epsilon * s_b.term.cost z + lossConstant :=
    fun z hz hv => add_le_add (mul_le_mul_of_nonneg_right hloss (hcost z hz hv)) hconst
  have hjoin : ∀ j', (displayedSourceOfBase F C γ scaleCoeff scaleRep h_src (E_base s_b.member)
      hready s_b.term).mechanism.joinIndex = some j' → s_b.term.mechanism.joinIndex = some j' :=
    fun j' h => (displayedMechanism_joinIndex F C γ scaleCoeff scaleRep _).symm.trans h
  have hnone : (displayedSourceOfBase F C γ scaleCoeff scaleRep h_src (E_base s_b.member)
      hready s_b.term).mechanism.joinIndex = none → s_b.term.mechanism.joinIndex = none :=
    fun h => (displayedMechanism_joinIndex F C γ scaleCoeff scaleRep _).symm.trans h
  refine
    { cost_large := fun z hz hcut hv =>
        (hbase.cost_large s_b z (hact z hz hv) hcut).trans
          (mul_le_mul_of_nonneg_right hloss (hcost z hz hv))
      raw_loss := fun hn sign' α' word hw z hz hcut hv demand hzD =>
        hraw (hnone hn) sign' α' word hw z (hact z hz hv) hcut demand hzD
      background_raw_loss := fun hn sign' j' α' l hreq word hw z hz hcut hv demand hzD => ?_
      background_loss := fun hn l word hw z hz hcut hv =>
        (hbase.cutoff_background_loss s_b (hnone hn) l word (hWQ.2.2.1 hw) z
          (hact z hz hv) hcut).trans (hmono z hz hv)
      rule_loss := fun c r hr' hd hl cos hc hm word hw z hz hcut hv =>
        (hbase.cutoff_rule_loss s_b c r hr' hd hl cos hc
          (displayedMechanism_eq_cutoff F C γ scaleCoeff scaleRep hm) word (hWQ.2.2.1 hw) z
          (hact z hz hv) hcut).trans (hmono z hz hv)
      normalization_loss := fun hn r hr' hb word hw z hz hcut hv => ?_
      join_room := fun j' hj => (B_base.join_precision_room s_b j' (hjoin j' hj)).trans
        (mul_le_mul_of_nonneg_right hreserve
          (mul_pos s_b.term.precision_positive s_b.term.costLower_positive).le)
      join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hc => ?_
      later_join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hd => ?_
      scale_loss := fun hn sign' j' l hjl z hz hcut hv hd =>
        (hbase.cutoff_scale_loss s_b (hnone hn) sign' j' l hjl z (hact z hz hv) hcut hd).trans
          (hmono z hz hv)
      join_factor_loss := fun j' hj z hz hcut hv => hjoinraw j' (hjoin j' hj) z (hact z hz hv) hcut }
  · obtain ⟨u, hu, hs, hbn, hlab⟩ := hreq
    exact (hbase.cutoff_background_raw_loss s_b (hnone hn) sign' j' α' l
      ⟨u, hWQ.2.2.2.1 u hu, hs, hbn, hlab⟩ word (hWQ.2.2.1 hw) z (hact z hz hv) hcut
      (by
        obtain ⟨v, hv', hs', hb', he', ho', hz'⟩ := demand
        exact ⟨v, hWQ.2.2.2.1 v hv', hs', hb', he', ho', hz'⟩) hzD).trans
      (hmono z hz hv)
  · have hzr : z ∈ ((A_base.test s_b.member).geometry.room s_b.sign r.band).domain :=
      hb ▸ PacketSourceIndex.mem_room_of_mem_active (hact z hz hv)
    rw [displayedNormalization_jet_eq_base F C γ scaleCoeff scaleRep h_src A_base E_base
      s_b.member s_b.sign r hr' (B_base.normalization s_b.member s_b.sign r hr') word hzr]
    exact (hbase.cutoff_normalization_loss s_b (hnone hn) r hr' hb word (hWQ.2.2.1 hw) z
      (hact z hz hv) hcut).trans (hmono z hz hv)
  · have hzr : z ∈ ((A_base.test s_b.member).geometry.room s_b.sign r.band).domain :=
      hb ▸ hc.1
    rw [displayedNormalization_jet_eq_base F C γ scaleCoeff scaleRep h_src A_base E_base
      s_b.member s_b.sign r hr' (B_base.normalization s_b.member s_b.sign r hr') word hzr]
    refine (hbase.join_normalization_loss s_b j' (hjoin j' hj) r hr' hb word (hWQ.2.2.1 hw) z
      (hact z hz hv) hcut hc).trans ?_
    have := mul_le_mul_of_nonneg_right hloss
      (joinCost_pos_of_room (A_base.test s_b.member) s_b.sign s_b.band j'
        (PacketSourceIndex.mem_room_of_mem_active (hact z hz hv))).le
    linarith
  · rw [displayedNormalization_jet_eq_base F C γ scaleCoeff scaleRep h_src A_base E_base
      s_b.member s_b.sign r hr' (B_base.normalization s_b.member s_b.sign r hr') word hd]
    refine (hbase.later_join_normalization_loss s_b j' (hjoin j' hj) r hr' hb word
      (hWQ.2.2.1 hw) z (hact z hz hv) hcut hd).trans ?_
    have := mul_le_mul_of_nonneg_right hloss
      (joinCost_pos_of_room (A_base.test s_b.member) s_b.sign s_b.band j'
        (PacketSourceIndex.mem_room_of_mem_active (hact z hz hv))).le
    linarith

end OutputLosses

/-- A nonnegative multiple of a vanishing modulus. -/
def scaledModulus (κ : ℝ) (hκ : 0 ≤ κ) (L : VanishingModulus) : VanishingModulus where
  value u := κ * L.value u
  nonnegative u := mul_nonneg hκ (L.nonnegative u)
  tends_zero := by simpa using L.tends_zero.const_mul κ

@[simp] theorem scaledModulus_value (κ : ℝ) (hκ : 0 ≤ κ) (L : VanishingModulus) (u : ℝ) :
    (scaledModulus κ hκ L).value u = κ * L.value u := rfl

section RawLoss

variable (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  {ι : Type} (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))
  (B_base : DifferentiatedPacketBounds A_base E_base)

/-- The displayed raws are loss-controlled wherever the base factors are: at a
point of a band room where every base factor, background and current scale has
logarithmic size at most `X = eta * U + c`, every requested displayed raw
jet has logarithmic size at most `κ X + κ'`, with `κ ≥ 1` and `κ' ≥ 0` fixed by
the request. A displayed raw is a finite sum of Taylor terms in the base
background raws, the exponentials of the backgrounds and the current scales
(04-calculus.tex:305–310,315–354,407–415). -/
structure DisplayedRawLoss (κ κ' : ℝ) : Prop where
  factor_ge_one : 1 ≤ κ
  shift_nonneg : 0 ≤ κ'
  raw_loss : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (U : ℝ),
    z ∈ ((A_base.test i).geometry.room sign j).domain →
    B_base.LossControlledAt eta c i sign j z U → ∀ sign' α',
    (A_base.test i).MainLossDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      sign' α' z →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
    z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).lossDomain sign' α' →
    logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
      sign' α').jet word z) ≤ κ * (eta * U + c) + κ'

/-- Wherever the later-band factors of the base are `o(V_j)` at a point, the
later-band factors of the displayed evaluations are bounded by `κ X + κ'` with
`X = eta * V_j + c` of the base: a displayed raw of band `l > j` is a
finite sum of Taylor terms in base factors of band `l` and the current scales
of its determination, and the background raws, backgrounds and scales are the
base ones (03-separation.tex:197–202; 04-calculus.tex:305–310,315–354,425–429). -/
structure DisplayedRawJoinLoss (B_base : DifferentiatedPacketBounds A_base E_base) (κ κ' : ℝ) : Prop where
  join_loss : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ (i : ι) (j : Fin m) (z : ℂ),
    JoinFactorsBoundedAt A_base E_base i j z
      (eta * (A_base.test i).path.joinCost j z.re + c) →
    JoinFactorsBoundedAt
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) i j z
      ((κ * eta) * (A_base.test i).path.joinCost j z.re + (κ * c + κ'))

variable {F C γ scaleCoeff scaleRep h_src A_base E_base B_base}

theorem DisplayedRawLoss.factor_nonneg {κ κ' : ℝ}
    (h : DisplayedRawLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ') : 0 ≤ κ :=
  zero_le_one.trans h.factor_ge_one

/-- At an own cutoff source of the base, the displayed raws have logarithmic
size at most the scaled loss times the cost plus the scaled constant. -/
theorem DisplayedRawLoss.at_source {κ κ' : ℝ}
    (h : DisplayedRawLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ')
    {eta c : ℝ} (heta : 0 ≤ eta) (hc : 0 ≤ c) {cut : RateThreshold m}
    (hbase : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
    (hn : s_b.term.mechanism.joinIndex = none) :
    ∀ sign' α',
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z ∈ s_b.active,
      cut.Ready (A_base.test s_b.member).path z.re →
      (A_base.test s_b.member).MainLossDemandAt
        (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign' α' z →
      z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base s_b.member)).lossDomain
        sign' α' →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
        (E_base s_b.member)).raw sign' α').jet word z) ≤
        (κ * eta) * s_b.term.cost z +
          (κ * c + κ') := by
  intro sign' α' word hw z hz hcut hl hzD
  have hb := h.raw_loss eta c heta hc s_b.member s_b.sign s_b.band z (s_b.term.cost z) (PacketSourceIndex.mem_room_of_mem_active hz)
    (B_base.lossControlledAt_of_source hbase s_b hn hz hcut) sign' α' hl word hw hzD
  have he : κ * (eta * s_b.term.cost z + c) + κ' =
      κ * eta * s_b.term.cost z + (κ * c + κ') := by ring
  linarith

end RawLoss

#print axioms displayedTermLosses_ofBase

end Hilbert16.ExponentialMonomial
