import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawAffineResponse
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Pulled bounds on a given family of the affine change

A family of the new point pushes to a family of the old point, and the old bounds on the pushed family pull back to
the pulled family. The pulled family has the tests of the given family up to the round trip of the ordinary tests
(the pull of a pushed test is the test), its threshold, and its own common bound and small jets. The bounds read the
family only through its tests and threshold, so they are read again on the given family with the round-trip tests,
which is the given family.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-! ### The round trip of tests -/

theorem affineOrdinaryMap_left_inv (t : Space n) :
    affineOrdinaryMap c b L.symm (affineOrdinaryMap b c L t) = t := by
  simp only [affineOrdinaryMap, map_add, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  abel

theorem ordinaryTest_ext {d N : ℕ} {e : Space d} {T T' : OrdinaryTest d e N} (hd : T.domain = T'.domain)
    (hv : T.value = T'.value) (hs : T.start = T'.start) (hw : T.halfWidth = T'.halfWidth)
    (hr : T.real_reference = T'.real_reference) : T = T' := by
  cases T
  cases T'
  cases hd
  cases hv
  cases hs
  cases hw
  cases hr
  rfl

theorem packetTest_ext {d : ℕ} {e : Space d} {R : PacketRequest m d k e} {T T' : PacketTest F d e R}
    (hp : T.path = T'.path) (ho : T.ordinary = T'.ordinary) (ha : T.workingAnchor = T'.workingAnchor)
    (hg : HEq T.geometry T'.geometry) : T = T' := by
  cases T
  cases T'
  cases hp
  cases ho
  cases ha
  cases hg
  rfl

theorem affineOrdinaryTest_roundtrip {N : ℕ} (T : OrdinaryTest n c N) :
    affineOrdinaryTest b c L (affineOrdinaryTest c b L.symm T) = T :=
  ordinaryTest_ext rfl (funext fun z => complexAffineOrdinary_left_inv b c L (T.value z)) rfl rfl
    (funext fun u => affineOrdinaryMap_left_inv L (T.real_reference u))

/-- The pull of a pushed test is the test. -/
theorem pull_push_test {W : PacketRequest m n k b} (T : PacketTest F n c (pullRequest b c L W)) :
    pullPacketTest b c L (pushPacketTest b c L T) = T :=
  packetTest_ext rfl (affineOrdinaryTest_roundtrip L T.ordinary) rfl HEq.rfl

theorem pullRequest_withItems (Q S : PacketRequest m n k b) :
    pullRequest b c L (Q.withItems S) = (pullRequest b c L Q).withItems (pullRequest b c L S) := rfl

/-! ### A family with other tests equal to its own -/

/-- A controlled family with tests equal to its own tests. -/
def _root_.Hilbert16.Blueprint.ControlledPacketTests.withTests {d : ℕ} {e : Space d} {R : PacketRequest m d k e}
    {ι : Type} (A : ControlledPacketTests F e R ι) (T : ι → PacketTest F d e R) (h : T = A.test) :
    ControlledPacketTests F e R ι :=
  { A with
    test := T
    ordinary_forward_strip := by subst h; exact A.ordinary_forward_strip
    ordinary_room_width := by subst h; exact A.ordinary_room_width
    start_floor := by subst h; exact A.start_floor
    anchor_floor := by subst h; exact A.anchor_floor
    polylog_bound := by subst h; exact A.polylog_bound
    buffer_bound := by subst h; exact A.buffer_bound
    free_rules := by subst h; exact A.free_rules
    cap_control := by subst h; exact A.cap_control
    comparisons_diverge := by subst h; exact A.comparisons_diverge
    ordinary_jet_bound := by subst h; exact A.ordinary_jet_bound
    positive_jet_small := by subst h; exact A.positive_jet_small
    background_domain := by subst h; exact A.background_domain
    background_value := by subst h; exact A.background_value
    background_reference := by subst h; exact A.background_reference
    geometry_bound := by subst h; exact A.geometry_bound
    geometry_error_bound := by subst h; exact A.geometry_error_bound
    individual_return := by subst h; exact A.individual_return
    ordinary_room_growth := by subst h; exact A.ordinary_room_growth
    ordinary_room_drift := by subst h; exact A.ordinary_room_drift
    ordinary_derivative_taylor := by subst h; exact A.ordinary_derivative_taylor }

theorem withTests_eq {d : ℕ} {e : Space d} {R : PacketRequest m d k e} {ι : Type} (A : ControlledPacketTests F e R ι)
    (T : ι → PacketTest F d e R) (h : T = A.test) : A.withTests T h = A := by
  subst h
  rfl

/-! ### The pulled bounds read on the family with the round-trip tests -/

section Retype

variable {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F c (pullRequest b c L Q) ι)

/-- The given family with the round-trip tests. -/
def roundFamily : ControlledPacketTests F c (pullRequest b c L Q) ι :=
  A.withTests (fun i => pullPacketTest b c L (pushPacketTest b c L (A.test i)))
    (funext fun i => pull_push_test L (A.test i))

theorem roundFamily_eq : roundFamily L A = A := withTests_eq _ _ _

variable {A} {S : PacketRequest m n k b} {K : PacketCore Tag F n c}
  {E : ∀ i, PacketEvaluation K ((pullControlled b c L ((pushControlled b c L A).withItems S)).test i)}

/-- A pulled transition on the family with the round-trip tests. -/
def retypeTransition {t : TransitionRequest m} {H : RateThreshold m} {M : ℝ}
    (U : UniformTransition (pullControlled b c L ((pushControlled b c L A).withItems S)) E t H M) :
    UniformTransition ((roundFamily L A).withItems (pullRequest b c L S)) E t H M :=
  { U with }

def retypeUniform (U : UniformPacketBounds (pullControlled b c L ((pushControlled b c L A).withItems S)) E) :
    UniformPacketBounds ((roundFamily L A).withItems (pullRequest b c L S)) E :=
  { U with transition := fun t ht => retypeTransition L (U.transition t ht) }

variable {U : UniformPacketBounds (pullControlled b c L ((pushControlled b c L A).withItems S)) E}

/-- A source of the read bounds is a source of the pulled bounds. -/
def retypeSource (s : PacketSourceIndex (retypeUniform (b := b) (c := c) (A := A) (S := S) (E := E) L U)) :
    PacketSourceIndex U :=
  ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩

def retypeFixed (D : FixedSourceLossData (pullControlled b c L ((pushControlled b c L A).withItems S)) E U) :
    FixedSourceLossData ((roundFamily L A).withItems (pullRequest b c L S)) E
      (retypeUniform (b := b) (c := c) (A := A) (S := S) (E := E) L U) :=
  { D with join_precision_room := fun s j h => D.join_precision_room (retypeSource (b := b) (c := c) L s) j h }

variable {D : FixedSourceLossData (pullControlled b c L ((pushControlled b c L A).withItems S)) E U}

theorem retypeNumerical {ε M : ℝ} {H : RateThreshold m}
    (h : NumericalSourceLossBounds (pullControlled b c L ((pushControlled b c L A).withItems S)) E U D ε M H) :
    NumericalSourceLossBounds ((roundFamily L A).withItems (pullRequest b c L S)) E
      (retypeUniform (b := b) (c := c) (A := A) (S := S) (E := E) L U) (retypeFixed (b := b) (c := c) L D) ε M H where
  cost_large s := h.cost_large (retypeSource (b := b) (c := c) L s)
  cutoff_raw_loss s := h.cutoff_raw_loss (retypeSource (b := b) (c := c) L s)
  cutoff_background_raw_loss s := h.cutoff_background_raw_loss (retypeSource (b := b) (c := c) L s)
  cutoff_background_loss s := h.cutoff_background_loss (retypeSource (b := b) (c := c) L s)
  cutoff_rule_loss s := h.cutoff_rule_loss (retypeSource (b := b) (c := c) L s)
  cutoff_normalization_loss s := h.cutoff_normalization_loss (retypeSource (b := b) (c := c) L s)
  cutoff_scale_loss s := h.cutoff_scale_loss (retypeSource (b := b) (c := c) L s)
  join_normalization_loss s := h.join_normalization_loss (retypeSource (b := b) (c := c) L s)
  later_join_normalization_loss s := h.later_join_normalization_loss (retypeSource (b := b) (c := c) L s)
  join_factor_loss s := h.join_factor_loss (retypeSource (b := b) (c := c) L s)

theorem retypeEvent (h : FixedSourceLossEvent (pullControlled b c L ((pushControlled b c L A).withItems S)) E U D) :
    FixedSourceLossEvent ((roundFamily L A).withItems (pullRequest b c L S)) E
      (retypeUniform (b := b) (c := c) (A := A) (S := S) (E := E) L U) (retypeFixed (b := b) (c := c) L D) := by
  intro ε hε
  obtain ⟨K₀, H₀, expr, tail⟩ := h ε hε
  exact ⟨K₀, H₀, expr, fun M H hM hH => ⟨(tail M H hM hH).1, fun hU => retypeNumerical (b := b) (c := c) L ((tail M H hM hH).2 hU)⟩⟩

end Retype

section RetypeBounds

variable {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F c (pullRequest b c L Q) ι}
  {S : PacketRequest m n k b} {K : PacketCore Tag F n c}
  {E : ∀ i, PacketEvaluation K ((pullControlled b c L ((pushControlled b c L A).withItems S)).test i)}

def retypeBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K' : ℝ}
    (U : UniformBackgroundTransition (pullControlled b c L ((pushControlled b c L A).withItems S)) E l sign j M H K') :
    UniformBackgroundTransition ((roundFamily L A).withItems (pullRequest b c L S)) E l sign j M H K' :=
  { U with }

def retypeBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K' : ℝ}
    (U : UniformBackgroundLabelTransition (pullControlled b c L ((pushControlled b c L A).withItems S)) E l sign j α
      M H K') :
    UniformBackgroundLabelTransition ((roundFamily L A).withItems (pullRequest b c L S)) E l sign j α M H K' :=
  { U with }

/-- Pulled differentiated bounds read on the family with the round-trip tests. -/
def retypeBounds (B : DifferentiatedPacketBounds (pullControlled b c L ((pushControlled b c L A).withItems S)) E) :
    DifferentiatedPacketBounds ((roundFamily L A).withItems (pullRequest b c L S)) E :=
  { toUniformPacketBounds := retypeUniform (b := b) (c := c) (A := A) (S := S) (E := E) L B.toUniformPacketBounds
    fixedSourceLossData := retypeFixed (b := b) (c := c) L B.fixedSourceLossData
    sourceLossEvent := retypeEvent (b := b) (c := c) L B.sourceLossEvent
    background_transition := fun l sign j t ht h =>
      retypeBackgroundTransition (b := b) (c := c) L (B.background_transition l sign j t ht h)
    background_label_transition := fun l sign j α t ht hα hl =>
      retypeBackgroundLabelTransition (b := b) (c := c) L (B.background_label_transition l sign j α t ht hα hl)
    differentiated_background_join := B.differentiated_background_join }

end RetypeBounds

#print axioms pull_push_test
#print axioms withTests_eq
#print axioms retypeBounds

end Hilbert16.CleanRoom.AffineListed
