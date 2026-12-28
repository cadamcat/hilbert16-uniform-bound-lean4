import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphSeedBounds
import Hilbert16.CleanRoom.Calculus.GraphSeedFormula
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The same numerical source terms at the admitted graph marks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E out : PacketEvaluation C T}

private theorem lossDomain_on_seed (h : SeedEvaluationAgreement E out) (sign : Bool) (α : PacketLabel m) :
    out.lossDomain sign α = E.lossDomain sign α := by
  have domain : out.domain sign α = E.domain sign α := h.domain (.raw sign α)
  unfold PacketEvaluation.lossDomain
  rw [domain]

private theorem rawDomain_on_seed (h : SeedEvaluationAgreement E out) (sign : Bool)
    (label : PacketLabel m) : out.domain sign label = E.domain sign label := h.domain (.raw sign label)

private theorem backgroundRawDomain_on_seed (h : SeedEvaluationAgreement E out) (l : Fin m)
    (sign : Bool) (label : PacketLabel m) :
    out.backgroundRawDomain l sign label = E.backgroundRawDomain l sign label :=
  h.domain (.backgroundRaw l sign label)

private theorem joinFactors_on_seed {ι : Type} {A : ControlledPacketTests F b R ι}
    {old new : ∀ i, PacketEvaluation C (A.test i)} (h : ∀ i, SeedEvaluationAgreement (old i) (new i))
    {i : ι} {j : Fin m} {z : ℂ} {cost : ℝ} (factors : JoinFactorsBoundedAt A old i j z cost) :
    JoinFactorsBoundedAt A new i j z cost := by
  refine ⟨?_, ?_, ?_, factors.2.2.2⟩
  · intro sign l α later demand word hw room dom
    have jet : ((new i).raw sign ⟨l.castSucc, α⟩).jet = ((old i).raw sign ⟨l.castSucc, α⟩).jet :=
      (h i).jet (.raw sign ⟨l.castSucc, α⟩)
    rw [jet]
    exact factors.1 sign l α later demand word hw room
      (rawDomain_on_seed (h i) sign ⟨l.castSucc, α⟩ ▸ dom)
  · intro sign l α r later label word hw room demand dom
    have jet : ((new i).backgroundRaw r sign ⟨l.castSucc, α⟩).jet =
        ((old i).backgroundRaw r sign ⟨l.castSucc, α⟩).jet :=
      (h i).jet (.backgroundRaw r sign ⟨l.castSucc, α⟩)
    rw [jet]
    exact factors.2.1 sign l α r later label word hw room demand
      (backgroundRawDomain_on_seed (h i) r sign ⟨l.castSucc, α⟩ ▸ dom)
  · intro sign l r later word hw room
    have jet : ((new i).background sign l r).jet = ((old i).background sign l r).jet :=
      (h i).jet (.background sign l r)
    rw [jet]
    exact factors.2.2.1 sign l r later word hw room

section Family

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {old new : ∀ i, PacketEvaluation C (A.test i)}
  (B : UniformPacketBounds A old) (h : ∀ i, SeedEvaluationAgreement (old i) (new i))

/-- The transported source has the same index, mechanism, active set and cost.
Source: `04-calculus.tex:101–127,407–429`. -/
def sourceIndexBeforeSeed (s : PacketSourceIndex (boundsOnSeed B h)) : PacketSourceIndex B :=
  ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩

private def fixedLossOnSeed (D : FixedSourceLossData A old B) :
    FixedSourceLossData A new (boundsOnSeed B h) where
  normalization i sign r hr := FormulaEvaluation.on_seed (D.normalization i sign r hr) (h i)
  join_precision_room := fun s j join => D.join_precision_room (sourceIndexBeforeSeed B h s) j join
  __ := D

private theorem numericalLossOnSeed {D : FixedSourceLossData A old B}
    {ε K : ℝ} {H : RateThreshold m} (loss : NumericalSourceLossBounds A old B D ε K H) :
    NumericalSourceLossBounds A new (boundsOnSeed B h) (fixedLossOnSeed B h D) ε K H where
  cost_large s := loss.cost_large (sourceIndexBeforeSeed B h s)
  cutoff_raw_loss := by
    intro s no sign α word hw z active ready demand dom
    have jet : ((new s.member).raw sign α).jet = ((old s.member).raw sign α).jet :=
      (h s.member).jet (.raw sign α)
    rw [jet]
    exact loss.cutoff_raw_loss (sourceIndexBeforeSeed B h s) no sign α word hw z active ready demand
      (lossDomain_on_seed (h s.member) sign α ▸ dom)
  cutoff_background_raw_loss := by
    intro s no sign j α l label word hw z active ready demand dom
    have jet : ((new s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
        ((old s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet :=
      (h s.member).jet (.backgroundRaw l sign ⟨j.castSucc, α⟩)
    rw [jet]
    exact loss.cutoff_background_raw_loss (sourceIndexBeforeSeed B h s) no sign j α l label word hw
      z active ready demand (backgroundRawDomain_on_seed (h s.member) l sign ⟨j.castSucc, α⟩ ▸ dom)
  cutoff_background_loss := by
    intro s no l word hw z active ready
    have jet : ((new s.member).background s.sign s.band l).jet =
        ((old s.member).background s.sign s.band l).jet :=
      (h s.member).jet (.background s.sign s.band l)
    rw [jet]
    exact loss.cutoff_background_loss (sourceIndexBeforeSeed B h s) no l word hw z active ready
  cutoff_rule_loss := by
    intro s c r hr hd hl cos hc kind word hw z active ready
    have jet : ((new s.member).cutoff c).jet = ((old s.member).cutoff c).jet :=
      (h s.member).jet (.cutoff c)
    rw [jet]
    exact loss.cutoff_rule_loss (sourceIndexBeforeSeed B h s) c r hr hd hl cos hc kind word hw z active ready
  cutoff_normalization_loss s := loss.cutoff_normalization_loss (sourceIndexBeforeSeed B h s)
  cutoff_scale_loss s := loss.cutoff_scale_loss (sourceIndexBeforeSeed B h s)
  join_normalization_loss s := loss.join_normalization_loss (sourceIndexBeforeSeed B h s)
  later_join_normalization_loss s := loss.later_join_normalization_loss (sourceIndexBeforeSeed B h s)
  join_factor_loss := by
    intro s j join z active ready
    exact joinFactors_on_seed h
      (loss.join_factor_loss (sourceIndexBeforeSeed B h s) j join z active ready)

end Family

section Differentiated

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {old new : ∀ i, PacketEvaluation C (A.test i)}

/-- The fixed truncations, paid source terms, and numerical self losses are saved on the
same working family at the admitted marks. Source: `04-calculus.tex:46–77,101–127,407–429`. -/
def differentiatedBoundsOnSeed (B : DifferentiatedPacketBounds A old)
    (h : ∀ i, SeedEvaluationAgreement (old i) (new i)) : DifferentiatedPacketBounds A new where
  toUniformPacketBounds := boundsOnSeed B.toUniformPacketBounds h
  fixedSourceLossData := fixedLossOnSeed B.toUniformPacketBounds h B.fixedSourceLossData
  sourceLossEvent := by
    intro ε positive
    obtain ⟨K, H, named, event⟩ := B.sourceLossEvent ε positive
    refine ⟨K, H, named, ?_⟩
    intro cost cut large contains
    obtain ⟨nonnegative, loss⟩ := event cost cut large contains
    exact ⟨nonnegative, fun baseline => numericalLossOnSeed B.toUniformPacketBounds h (loss baseline)⟩
  background_transition l sign j t ht matchAt :=
    let V := B.background_transition l sign j t ht matchAt
    { V with
      evaluation := fun i => FormulaEvaluation.on_seed (V.evaluation i) (h i)
      estimate := V.estimate
      zero_child := by
        intro i next word hw z fringe
        have child : ((new i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet =
            ((old i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet :=
          (h i).jet (.backgroundRaw l sign (PacketLabel.child j 0 0))
        have band : ((new i).background sign ⟨j.val + 1, next⟩ l).jet =
            ((old i).background sign ⟨j.val + 1, next⟩ l).jet :=
          (h i).jet (.background sign ⟨j.val + 1, next⟩ l)
        rw [child, band]
        exact V.zero_child i next word hw z fringe }
  background_label_transition l sign j α t ht nonzero requested :=
    let V := B.background_label_transition l sign j α t ht nonzero requested
    { V with
      evaluation := fun i => FormulaEvaluation.on_seed (V.evaluation i) (h i)
      estimate := V.estimate }
  differentiated_background_join := by
    intro i sign j next l word hw z collar ready
    have inner : ((new i).background sign j l).jet = ((old i).background sign j l).jet :=
      (h i).jet (.background sign j l)
    have outer : ((new i).background sign ⟨j.val + 1, next⟩ l).jet =
        ((old i).background sign ⟨j.val + 1, next⟩ l).jet :=
      (h i).jet (.background sign ⟨j.val + 1, next⟩ l)
    rw [inner, outer]
    exact B.differentiated_background_join i sign j next l word hw z collar ready

/-- The same numerical source cut and constant serve the retagged bounds.
Source: `04-calculus.tex:59–77,95–109,407–429`. -/
theorem numericalSourceLossesOnSeed (B : DifferentiatedPacketBounds A old)
    (h : ∀ i, SeedEvaluationAgreement (old i) (new i)) (losses : NumericalSourceLossesOn old B) :
    NumericalSourceLossesOn new (differentiatedBoundsOnSeed B h) := by
  intro ε positive
  obtain ⟨K, H, nonnegative, common, loss⟩ := losses ε positive
  exact ⟨K, H, nonnegative, common, numericalLossOnSeed B.toUniformPacketBounds h loss⟩

/-- The factors of one output at another output's source use the same numerical costs and
the same join weight when their admitted representatives give equal independent germs.
Source: `04-calculus.tex:101–127,223–241,407–429`. -/
theorem crossLossOnSeed {C' : PacketCore Tag F n b}
    {other otherNew : ∀ i, PacketEvaluation C' (A.test i)}
    (B : DifferentiatedPacketBounds A old) (B' : DifferentiatedPacketBounds A other)
    (h : ∀ i, SeedEvaluationAgreement (old i) (new i))
    (h' : ∀ i, SeedEvaluationAgreement (other i) (otherNew i))
    {ε K weight : ℝ} {H : RateThreshold m}
    (src : PacketSourceIndex (differentiatedBoundsOnSeed B' h').toUniformPacketBounds)
    (loss : NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData
      (sourceIndexBeforeSeed B'.toUniformPacketBounds h' src) H ε K weight) :
    NumericalCrossLossAt (differentiatedBoundsOnSeed B h).toUniformPacketBounds
      (differentiatedBoundsOnSeed B h).fixedSourceLossData src H ε K weight := by
  refine ⟨?_, ?_⟩
  · intro no z active ready
    obtain ⟨main, backRaw, back, normalization⟩ := loss.1 no z active ready
    refine ⟨?_, ?_, ?_, normalization⟩
    · intro sign α demand word hw dom
      have jets : ((new src.member).raw sign α).jet = ((old src.member).raw sign α).jet :=
        (h src.member).jet (.raw sign α)
      rw [jets]
      exact main sign α demand word hw (lossDomain_on_seed (h src.member) sign α ▸ dom)
    · intro sign j α l label word hw demand dom
      have jets : ((new src.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
          ((old src.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet :=
        (h src.member).jet (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      rw [jets]
      exact backRaw sign j α l label word hw demand
        (backgroundRawDomain_on_seed (h src.member) l sign ⟨j.castSucc, α⟩ ▸ dom)
    · intro l word hw
      have jets : ((new src.member).background src.sign src.band l).jet =
          ((old src.member).background src.sign src.band l).jet :=
        (h src.member).jet (.background src.sign src.band l)
      rw [jets]
      exact back l word hw
  · intro j join z active ready
    obtain ⟨norm, later, factors⟩ := loss.2 j join z active ready
    exact ⟨norm, later, joinFactors_on_seed h factors⟩

/-- Every fixed growth profile established on the working family holds at the supplied
marks of the same ambient germs. Source: `04-calculus.tex:59–77,95–109,223–241`. -/
theorem packetLabelGrowthOnSeed (h : ∀ i, SeedEvaluationAgreement (old i) (new i))
    {L : PacketRequest m n k b} {K : ℝ} (growth : PacketLabelGrowth A old L K) :
    PacketLabelGrowth A new L K := by
  obtain ⟨H, named, growth⟩ := growth
  refine ⟨H, named, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α word hw z hz
    have jet : ((new i).raw sign ⟨j.castSucc, α⟩).jet = ((old i).raw sign ⟨j.castSucc, α⟩).jet :=
      (h i).jet (.raw sign ⟨j.castSucc, α⟩)
    rw [jet]
    exact growth.raw_growth i sign j α word hw z hz
  · intro i sign j α word hw z hz demand
    have jet : ((new i).raw sign ⟨j.castSucc, α⟩).jet = ((old i).raw sign ⟨j.castSucc, α⟩).jet :=
      (h i).jet (.raw sign ⟨j.castSucc, α⟩)
    rw [jet]
    exact growth.side_growth i sign j α word hw z hz demand
  · intro i sign j α l label word hw z below ready demand
    have jet : ((new i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
        ((old i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet :=
      (h i).jet (.backgroundRaw l sign ⟨j.castSucc, α⟩)
    rw [jet]
    exact growth.background_raw_growth i sign j α l label word hw z below ready demand
  · intro i sign j α l label word hw z fringe ready demand
    have jet : ((new i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
        ((old i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet :=
      (h i).jet (.backgroundRaw l sign ⟨j.castSucc, α⟩)
    rw [jet]
    exact growth.background_raw_side i sign j α l label word hw z fringe ready demand

end Differentiated

#print axioms sourceIndexBeforeSeed
#print axioms differentiatedBoundsOnSeed
#print axioms numericalSourceLossesOnSeed
#print axioms crossLossOnSeed
#print axioms packetLabelGrowthOnSeed

end Hilbert16.CleanRoom
