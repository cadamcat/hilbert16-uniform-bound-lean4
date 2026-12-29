import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.CleanRoom.PassiveChart
/-! # The served chart of a passive extension

A served chart of a core gives a served chart of its passive extension: the passive extension of the chart, with the
marks, the order and the power of the old one. Trials of the passive chart project to trials of the old chart: the
strip tests forget the added ordinary coordinates, and they are read on half their strip. The old chart serves the
projected trials at the projected request. The rooms of an old serving lie in the ordinary domains of its tests, which
are the half strips, so they are thin for the passive strip tests: every old member, with the passive strip test as
its ordinary test, its flag evaluation read through the projection and its own backgrounds and constants, is a member
of a serving of the passive chart (`FrameServing.exists_ofMembers`), once the rate and gap comparisons of the reference
family are added to the threshold. The own logarithm of a band, read through the projection, grows with the old
constant. The slow backgrounds extend in the same way.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`;
`04-calculus.tex:36–77,95–127,223–241,663–694,705–711,747–786,795–855,1089–1144`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### The projection forgetting the added coordinates -/

/-! ### Strip tests on half their strip -/

theorem interpolationStrip_half {w : ℝ} (hw : 0 < w) : interpolationStrip (w / 2) ⊆ interpolationStrip w := by
  intro z hz
  change |z.im| < w / 2 at hz
  change |z.im| < w
  linarith [half_lt_self hw]

/-- An ordinary test read on a strip inside its domain. -/
def _root_.Hilbert16.Blueprint.OrdinaryTest.onStrip {d N : ℕ} {c : Space d} (T : OrdinaryTest d c N) (w : ℝ)
    (hw : 0 < w) (sub : interpolationStrip w ⊆ T.domain) : OrdinaryTest d c N where
  domain := interpolationStrip w
  domain_open := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  value := T.value
  holomorphic := T.holomorphic.mono sub
  real_symmetric z hz hzs := T.real_symmetric z (sub hz) (sub hzs)
  start := T.start
  halfWidth := w
  halfWidth_positive := hw
  forward_domain _ _ hz := hz
  real_reference := T.real_reference
  real_agreement u hu := T.real_agreement u (sub hu)
  return_to_germ := T.return_to_germ
  slow_jets := T.slow_jets

/-! ### Trials projected to the old chart -/

section Trials

variable {K : PacketCore Tag F n b} {near : Set (ComplexSpace (n + q))} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

theorem ready_append_left {P : FreePath F} {u : ℝ} {H₁ H₂ : RateThreshold m}
    (h : RateThreshold.Ready ⟨H₁.comparisons ++ H₂.comparisons⟩ P u) : H₁.Ready P u :=
  fun e he => h e (List.mem_append_left _ he)

theorem ready_append_right {P : FreePath F} {u : ℝ} {H₁ H₂ : RateThreshold m}
    (h : RateThreshold.Ready ⟨H₁.comparisons ++ H₂.comparisons⟩ P u) : H₂.Ready P u :=
  fun e he => h e (List.mem_append_right _ he)

variable {X : FrameTrials (passiveChart K q r) near order A}

end Trials

/-! ### Members of a serving of the passive chart -/

section MemberTests

variable {K : PacketCore Tag F n b} {W : PacketRequest m (n + q) k (Fin.append b r)}

variable {U : PacketTest F n b (projectRequest r W)} {T : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder}
  {range : ∀ sign j z, z ∈ (U.geometry.room sign j).domain → z ∈ T.domain ∧ T.value z ∈ W.ordinary.larger}
  {start : T.start ≤ U.workingAnchor - W.backstep}

end MemberTests

section Members

variable {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {W : PacketRequest m (n + q) k (Fin.append b r)} {near : Set (ComplexSpace (n + q))} {order n₁ : ℕ}
  {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
  {X : FrameTrials (passiveChart K q r) near order A} {index : κ → ι}

end Members

/-! ### The service of the frame on the passive chart -/

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

/-! ### Slow backgrounds and the served chart -/

end Hilbert16.CleanRoom.PassiveLaw
