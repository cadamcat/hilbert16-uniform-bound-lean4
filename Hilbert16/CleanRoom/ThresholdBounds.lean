import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.StartThreshold
/-! # The common differentiated bounds after retaining the initial threshold -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StartThreshold

open Filter Set Hilbert16.Blueprint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {C : PacketCore T F n b}
  (A B : ControlledPacketTests F b R ℕ) {s a : ℕ → ℝ}
  (cut : ∀ q, PacketTestStartRestriction (A.test q) (B.test q) (s q) (a q))
  (back : ExpressionsKept B A)
  (E : ∀ i, PacketEvaluation C (B.test i))

/-- The actual thresholds of the estimates do not change. Only
the inclusion of their comparison expressions needs to be composed
with the retained list. Source: `04-calculus.tex:46–77,223–231`. -/
def uniform (back : ExpressionsKept B A) (U : UniformPacketBounds B E) :
    UniformPacketBounds (family A B cut) E :=
  { U with
    threshold_expressions := keeps A B cut back _ U.threshold_expressions
    transition := fun t ht => {
      truncation := (U.transition t ht).truncation
      truncation_terms := (U.transition t ht).truncation_terms
      evaluation := (U.transition t ht).evaluation
      estimate := (U.transition t ht).estimate } }

variable (U : UniformPacketBounds B E)

def sourceIndex (x : PacketSourceIndex (uniform A B cut E back U)) :
    PacketSourceIndex U :=
  ⟨x.member,x.sign,x.band,x.atom,x.requested,x.word,x.word_requested,x.direction,x.index⟩

def losses (D : FixedSourceLossData B E U) :
    FixedSourceLossData (family A B cut) E (uniform A B cut E back U) :=
  { D with join_precision_room := fun x => D.join_precision_room (sourceIndex A B cut back E U x) }

theorem numerical (D : FixedSourceLossData B E U) {ε K : ℝ} {H : RateThreshold m}
    (h : NumericalSourceLossBounds B E U D ε K H) :
    NumericalSourceLossBounds (family A B cut) E (uniform A B cut E back U)
      (losses A B cut back E U D) ε K H := by
  let src := sourceIndex A B cut back E U
  exact {
    cost_large := fun x => h.cost_large (src x)
    cutoff_raw_loss := fun x => h.cutoff_raw_loss (src x)
    cutoff_background_raw_loss := fun x => h.cutoff_background_raw_loss (src x)
    cutoff_background_loss := fun x => h.cutoff_background_loss (src x)
    cutoff_rule_loss := fun x => h.cutoff_rule_loss (src x)
    cutoff_normalization_loss := fun x => h.cutoff_normalization_loss (src x)
    cutoff_scale_loss := fun x => h.cutoff_scale_loss (src x)
    join_normalization_loss := fun x => h.join_normalization_loss (src x)
    later_join_normalization_loss := fun x => h.later_join_normalization_loss (src x)
    join_factor_loss := fun x => h.join_factor_loss (src x) }

/-- The same transition and defect sources supply the estimates on
the selected later family with the original comparison threshold.
Source: `03-separation.tex:91–112,174–205`, `04-calculus.tex:46–77`. -/
def bounds (back : ExpressionsKept B A) (D : DifferentiatedPacketBounds B E) :
    DifferentiatedPacketBounds (family A B cut) E where
  toUniformPacketBounds := uniform A B cut E back D.toUniformPacketBounds
  fixedSourceLossData := losses A B cut back E D.toUniformPacketBounds D.fixedSourceLossData
  sourceLossEvent := by
    intro ε pos
    obtain ⟨k,H,listed,valid⟩ := D.sourceLossEvent ε pos
    refine ⟨k,H,keeps A B cut back _ listed,fun K H' hk hH => ?_⟩
    obtain ⟨nonneg,transfer⟩ := valid K H' hk hH
    exact ⟨nonneg,fun h => numerical A B cut back E _ _ (transfer h)⟩
  background_transition l sign j t ht matchAt := {
    truncation := (D.background_transition l sign j t ht matchAt).truncation
    cutoff_positive := (D.background_transition l sign j t ht matchAt).cutoff_positive
    truncation_terms := (D.background_transition l sign j t ht matchAt).truncation_terms
    evaluation := (D.background_transition l sign j t ht matchAt).evaluation
    estimate := (D.background_transition l sign j t ht matchAt).estimate
    zero_child := (D.background_transition l sign j t ht matchAt).zero_child }
  background_label_transition l sign j α t ht hα label := {
    truncation := (D.background_label_transition l sign j α t ht hα label).truncation
    truncation_terms := (D.background_label_transition l sign j α t ht hα label).truncation_terms
    evaluation := (D.background_label_transition l sign j α t ht hα label).evaluation
    estimate := (D.background_label_transition l sign j α t ht hα label).estimate }
  differentiated_background_join := D.differentiated_background_join

#print axioms bounds

end Hilbert16.CleanRoom.StartThreshold
