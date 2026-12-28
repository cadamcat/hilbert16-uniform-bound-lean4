import Mathlib.Analysis.Calculus.FDeriv.Add
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TransitionIdentity
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketDesign.CentralArithmetic
import Hilbert16.PacketDesign.SumAtlas
import Hilbert16.PacketDesign.SumTree
/-!
# Packet core of a sum

The operated atlas is the sum of the two atlases. Backgrounds, logarithms,
primitive lifts, cutoffs, and the real scale stay with the first summand.
The real domain is the intersection, and the real value is the sum.
Source: `04-calculus.tex:184–205,245–277`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set Filter
open Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The packet core of a sum. `C1` supplies the retained flag. On the
intersection of the real domains the two real lifts agree, and the free
domains are the same, so the product decomposition survives. -/
def sumPacketCore (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x) :
    PacketCore Tag F n b where
  toPacketAtlas := sumPacketAtlas C1.toPacketAtlas C2.toPacketAtlas
  PrimitiveLift := C1.PrimitiveLift
  primitiveLift := C1.primitiveLift
  backgroundAtlas := C1.backgroundAtlas
  background_positive := C1.background_positive
  background_nonnegative_children := C1.background_nonnegative_children
  background := C1.background
  background_raw_identity := C1.background_raw_identity
  background_independent := C1.background_independent
  logarithm := C1.logarithm
  flag_identity := C1.flag_identity
  firstBand := C1.firstBand
  firstBand_zero := C1.firstBand_zero
  realDomain := C1.realDomain ∩ C2.realDomain
  realDomain_open := C1.realDomain_open.inter C2.realDomain_open
  ordinaryDomain := C1.ordinaryDomain ∩ C2.ordinaryDomain
  ordinaryDomain_open := C1.ordinaryDomain_open.inter C2.ordinaryDomain_open
  ordinary_contains := ⟨C1.ordinary_contains, C2.ordinary_contains⟩
  freeDomain := C1.freeDomain
  freeDomain_open := C1.freeDomain_open
  real_domain_product := by
    intro x
    constructor
    · intro hx
      have h1 := (C1.real_domain_product x).mp hx.1
      have h2 := (C2.real_domain_product x).mp hx.2
      exact ⟨⟨h1.1, h2.1⟩, h1.2⟩
    · intro hx
      refine ⟨(C1.real_domain_product x).mpr ⟨hx.1.1, hx.2⟩,
        (C2.real_domain_product x).mpr ⟨hx.1.2, ?_⟩⟩
      rw [hfree]
      exact hx.2
  realLift := C1.realLift
  realLift_locally_fixed := by
    intro x hx
    obtain ⟨U, hU, hxU, hconst⟩ := C1.realLift_locally_fixed x hx.1
    refine ⟨U ∩ C2.realDomain, hU.inter C2.realDomain_open, ⟨hxU, hx.2⟩, ?_⟩
    intro y hy
    have hy1 := hconst y hy.1
    exact ⟨⟨hy1.1, hy.2⟩, hy1.2⟩
  realCentral := fun x hx => {
    representative := ⟨
      (C1.realCentral x hx.1).representative,
      (C2.realCentral x hx.2).representative,
      by
        rw [(C1.realCentral x hx.1).same_lift, (C2.realCentral x hx.2).same_lift]
        exact (hlift x hx).symm⟩
    contains := ⟨(C1.realCentral x hx.1).contains, (C2.realCentral x hx.2).contains⟩
    same_lift := (C1.realCentral x hx.1).same_lift
  }
  realRawRoot := fun sign x hx => by
    obtain ⟨s1⟩ := C1.realRawRoot sign x hx.1
    obtain ⟨s2⟩ := C2.realRawRoot sign x hx.2
    refine ⟨{
      representative := ⟨s1.representative, s2.representative, ?_⟩
      contains := ⟨s1.contains, s2.contains⟩
      same_lift := ?_ }⟩
    · rw [s1.same_lift, s2.same_lift]
      exact (hlift x hx).symm
    · exact s1.same_lift
  realFunction := fun x => C1.realFunction x + C2.realFunction x
  realFunction_analytic :=
    (C1.realFunction_analytic.mono inter_subset_left).add
      (C2.realFunction_analytic.mono inter_subset_right)
  realFunction_identity := by
    intro x hx
    have h1 := C1.realFunction_identity x hx.1
    have h2 := C2.realFunction_identity x hx.2
    unfold RepresentativeAt.value at h1 h2
    change C1.central.value (C1.realCentral x hx.1).representative (fun j => (x j : ℂ)) +
        C2.central.value (C2.realCentral x hx.2).representative (fun j => (x j : ℂ)) =
      C1.realFunction x + C2.realFunction x
    rw [h1, h2]
  realLogarithm := fun x hx i => C1.realLogarithm x hx.1 i
  realBackground := fun x hx i => C1.realBackground x hx.1 i
  realScaleFunction := C1.realScaleFunction
  realScale_analytic := C1.realScale_analytic.mono inter_subset_left
  realScale_identity := fun x hx i => C1.realScale_identity x hx.1 i
  realBackgroundFunction := C1.realBackgroundFunction
  realBackground_analytic := C1.realBackground_analytic.mono inter_subset_left
  realBackground_identity := fun x hx i => C1.realBackground_identity x hx.1 i
  real_logarithm_values := fun x hx i => C1.real_logarithm_values x hx.1 i
  real_background_values := fun x hx i => C1.real_background_values x hx.1 i
  real_background_bounded := by
    obtain ⟨M, hM, hbound⟩ := C1.real_background_bounded
    exact ⟨M, hM, fun x hx i => hbound x hx.1 i⟩
  Cutoff := C1.Cutoff
  cutoff := C1.cutoff
  cutoff_real := C1.cutoff_real

theorem sumPacketCore_central (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x) :
    (sumPacketCore C1 C2 hfree hlift).central = sumLifted C1.central C2.central := rfl

theorem sumPacketCore_raw (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (α : PacketLabel m) :
    (sumPacketCore C1 C2 hfree hlift).raw sign α =
      sumLifted (C1.raw sign α) (C2.raw sign α) := rfl

theorem sumPacketCore_realFunction (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (x : Space (n + k)) :
    (sumPacketCore C1 C2 hfree hlift).realFunction x =
      C1.realFunction x + C2.realFunction x := rfl

theorem sumPacketCore_freeDomain (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x) :
    (sumPacketCore C1 C2 hfree hlift).freeDomain = C1.freeDomain := rfl

/-- Two fields on one retained flag have one free domain, and their real
lifts agree on the intersection. -/
theorem sumFlag_agreement (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q) :
    Q.core.freeDomain = P.core.freeDomain ∧
      ∀ x, x ∈ P.core.realDomain ∩ Q.core.realDomain →
        Q.core.realLift x = P.core.realLift x := by
  refine ⟨hQ.free_eq.trans hP.free_eq.symm, ?_⟩
  intro x hx
  rw [hQ.lift x hx.2, hP.lift x hx.1]

/-- The sum core of two fields that share the layer flag. -/
def sumCoreOfFlags (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q) :
    PacketCore Tag F n b :=
  sumPacketCore P.core Q.core (sumFlag_agreement Layer P Q hP hQ).1
    (sumFlag_agreement Layer P Q hP hQ).2

theorem sumCoreOfFlags_realValue (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q) (x : Space (n + k))
    (hx : x ∈ (sumCoreOfFlags Layer P Q hP hQ).realDomain) :
    (sumCoreOfFlags Layer P Q hP hQ).realFunction x =
      ((P.value x + Q.value x : ℝ) : ℂ) := by
  have hPeq : P.core.realFunction x = (P.value x : ℂ) :=
    (P.core.realFunction_identity x hx.1).symm.trans (P.actual x hx.1)
  have hQeq : Q.core.realFunction x = (Q.value x : ℂ) :=
    (Q.core.realFunction_identity x hx.2).symm.trans (Q.actual x hx.2)
  unfold sumCoreOfFlags
  rw [sumPacketCore_realFunction, hPeq, hQeq, Complex.ofReal_add]

/-- Flag carriers of the sum core on the intersection of two fields that
share the layer flag. The real scale is the layer scale. Packet data is a
separate input. Source: `04-calculus.tex:184–205,245–277`;
`05-elimination.tex:35–39`. -/
structure SumFlagCarriers (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q) : Prop where
  ordinary_subset :
    (sumCoreOfFlags Layer P Q hP hQ).ordinaryDomain ⊆ Layer.core.ordinaryDomain
  free_eq : (sumCoreOfFlags Layer P Q hP hQ).freeDomain = Layer.core.freeDomain
  domain_subset :
    (sumCoreOfFlags Layer P Q hP hQ).realDomain ⊆ Layer.core.realDomain
  background_atlas :
    (sumCoreOfFlags Layer P Q hP hQ).backgroundAtlas = Layer.core.backgroundAtlas
  background : (sumCoreOfFlags Layer P Q hP hQ).background = Layer.core.background
  logarithm : (sumCoreOfFlags Layer P Q hP hQ).logarithm = Layer.core.logarithm
  lift : ∀ x ∈ (sumCoreOfFlags Layer P Q hP hQ).realDomain,
    (sumCoreOfFlags Layer P Q hP hQ).realLift x = Layer.core.realLift x
  realScale : ∀ x ∈ (sumCoreOfFlags Layer P Q hP hQ).realDomain,
    (sumCoreOfFlags Layer P Q hP hQ).realScaleFunction x = Layer.scale x

theorem sumCoreOfFlags_flagCarriers (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q) :
    SumFlagCarriers Layer P Q hP hQ where
  ordinary_subset := fun _ hx => hP.ordinary_subset hx.1
  free_eq := by
    have hsum : (sumCoreOfFlags Layer P Q hP hQ).freeDomain = P.core.freeDomain := rfl
    exact hsum.trans hP.free_eq
  domain_subset := fun _ hx => hP.domain_subset hx.1
  background_atlas := by
    have hsum :
        (sumCoreOfFlags Layer P Q hP hQ).backgroundAtlas = P.core.backgroundAtlas := rfl
    exact hsum.trans hP.background_atlas
  background := by
    have hsum : (sumCoreOfFlags Layer P Q hP hQ).background = P.core.background := rfl
    exact hsum.trans hP.background
  logarithm := by
    have hsum : (sumCoreOfFlags Layer P Q hP hQ).logarithm = P.core.logarithm := rfl
    exact hsum.trans hP.logarithm
  lift := by
    intro x hx
    have hsum : (sumCoreOfFlags Layer P Q hP hQ).realLift x = P.core.realLift x := rfl
    exact hsum.trans (hP.lift x hx.1)
  realScale := by
    intro x hx
    funext i
    have hsum :
        (sumCoreOfFlags Layer P Q hP hQ).realScaleFunction x i =
          P.core.realScaleFunction x i := rfl
    have hPscale : P.scale x i = P.core.realScaleFunction x i := by
      simp only [RealPacketField.scale, dif_pos hx.1]
      exact (P.core.realScale_identity x hx.1 i).symm
    rw [hsum, ← hPscale]
    exact congrFun (hP.scale x hx.1) i

/-- The sum of two actual real values is real on the intersection.
Packet data remains a separate input.
Source: `04-calculus.tex:184–205`. -/
theorem sumCoreOfFlags_realFunction_im (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q)
    {x : Space (n + k)}
    (hx : x ∈ (sumCoreOfFlags Layer P Q hP hQ).realDomain) :
    ((sumCoreOfFlags Layer P Q hP hQ).realFunction x).im = 0 := by
  rw [sumCoreOfFlags_realValue Layer P Q hP hQ x hx]
  exact Complex.ofReal_im _

/-- A saturated anchor sequence of the first field remains a regime of the
sum once every anchor also lies in the second real domain. The flag, the
ordinary limit, and the logarithm and background representatives stay those
of the first field. Packet data is not assembled.
Source: `04-calculus.tex:184–205`; `03-separation.tex:62–77`. -/
def sumCoreOfFlags_regimeWitness (Layer P Q : RealPacketField Tag F n b)
    (hP : SamePacketFlag Layer P) (hQ : SamePacketFlag Layer Q)
    (W : PacketRegimeWitness P.core)
    (hsub : ∀ q, W.point q ∈ Q.core.realDomain) :
    PacketRegimeWitness (sumCoreOfFlags Layer P Q hP hQ) :=
  let hadm : ∀ q, W.point q ∈ (sumCoreOfFlags Layer P Q hP hQ).realDomain :=
    fun q => ⟨W.admissible q, hsub q⟩
  { point := W.point
    admissible := hadm
    ordinary_converges := W.ordinary_converges
    flag := W.flag
    flag_saturated := W.flag_saturated
    flag_scale := by
      intro q i
      have hlog :
          (sumCoreOfFlags Layer P Q hP hQ).realLogarithm (W.point q) (hadm q) i =
            P.core.realLogarithm (W.point q) (W.admissible q) i := rfl
      rw [hlog]
      exact W.flag_scale q i
    flag_background := by
      intro q i
      have hbg :
          (sumCoreOfFlags Layer P Q hP hQ).realBackground (W.point q) (hadm q) i =
            P.core.realBackground (W.point q) (W.admissible q) i := rfl
      rw [hbg]
      exact W.flag_background q i }

/-- Two plans of one request give a plan for the sum when they share the
working request and every transition cutoff. The raw truncation is the union
of the two child sets. The background truncation stays the first plan's,
because the sum keeps that background atlas. Packet data is not assembled.
Source: `04-calculus.tex:184–196,291–312`. -/
def sumPacketCore_plan
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff) :
    PlannedPacketRequest (sumPacketCore C1 C2 hfree hlift) R where
  toQuantitativePacketPlan := P1.toQuantitativePacketPlan
  buffer_requests := P1.buffer_requests
  safe_interval := P1.safe_interval
  collar_window := P1.collar_window
  truncation := fun t ht =>
    sumPrefixTruncation (P1.truncation t ht)
      (P2.truncation t (hwork.symm ▸ ht)) (hcut t ht)
  truncation_terms := fun t ht a ha => by
    rcases Finset.mem_union.mp ha with h | h
    exacts [P1.truncation_terms t ht a h, P2.truncation_terms t (hwork.symm ▸ ht) a h]
  child_use := by
    intro t ht a ha
    have ht2 : t ∈ P2.working.transitions := hwork.symm ▸ ht
    have hterms :
        (sumPrefixTruncation (P1.truncation t ht) (P2.truncation t ht2) (hcut t ht)).terms =
          (P1.truncation t ht).terms ∪ (P2.truncation t ht2).terms := rfl
    rw [hterms] at ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact P1.child_use t ht a ha1
    · have hmem := P2.child_use t ht2 a ha2
      simpa [hwork] using hmem
  backgroundTruncation := fun l sign j t ht =>
    P1.backgroundTruncation l sign j t ht
  backgroundTruncation_terms := fun l sign j t ht matchAt a ha =>
    P1.backgroundTruncation_terms l sign j t ht matchAt a ha
  background_child_use := fun l sign j t ht matchAt a ha =>
    P1.background_child_use l sign j t ht matchAt a ha

/-- The sum plan uses the first plan's working request.
Source: `04-calculus.tex:34–42,291–312`. -/
theorem sumPacketCore_plan_working
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff) :
    (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).working = P1.working :=
  rfl

/-- The sum plan uses the first plan's comparison list.
Source: `04-calculus.tex:34–42`. -/
theorem sumPacketCore_plan_comparisons
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff) :
    (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).comparisons =
      P1.comparisons :=
  rfl

/-- A family that covers the first plan's comparisons covers the sum plan.
Source: `04-calculus.tex:34–42,184–205`. -/
theorem sumPacketCore_plan_covers
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff)
    {ι : Type} (A : ControlledPacketTests F b P1.working ι)
    (hcov : A.Covers P1.comparisons) :
    A.Covers (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).comparisons := by
  rw [sumPacketCore_plan_comparisons C1 C2 hfree hlift R P1 P2 hwork hcut]
  exact hcov

/-- Retained joins of the first working request stay the joins of the sum plan.
Source: `04-calculus.tex:34–42`. -/
theorem sumPacketCore_plan_retainedJoins
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff)
    (hjoins : P1.working.retainedJoins = R.retainedJoins) :
    (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).working.retainedJoins =
      R.retainedJoins := by
  rw [sumPacketCore_plan_working C1 C2 hfree hlift R P1 P2 hwork hcut]
  exact hjoins

/-- A later-request extension of the first plans is an extension of the sum
plans. The sum keeps each first plan's working request.
Source: `04-calculus.tex:34–42,67–77`. -/
theorem sumPacketCore_plan_extension
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R R' : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff)
    (P1' : PlannedPacketRequest C1 R')
    (P2' : PlannedPacketRequest C2 R')
    (hwork' : P2'.working = P1'.working)
    (hcut' : ∀ t (ht : t ∈ P1'.working.transitions),
      (P1'.truncation t ht).cutoff =
        (P2'.truncation t (hwork'.symm ▸ ht)).cutoff)
    (h : LaterRequestExtension P1.working P1'.working) :
    LaterRequestExtension
      (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).working
      (sumPacketCore_plan C1 C2 hfree hlift R' P1' P2' hwork' hcut').working := by
  rw [sumPacketCore_plan_working C1 C2 hfree hlift R P1 P2 hwork hcut,
    sumPacketCore_plan_working C1 C2 hfree hlift R' P1' P2' hwork' hcut']
  exact h

/-- A point of one larger ordinary room lies in the sum once it lies in
both input ordinary domains. Source: `04-calculus.tex:34–42,184–205`. -/
theorem sumPacketCore_ordinary_room
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {t : Space n} {larger : Set (ComplexSpace n)}
    (h1 : (fun j => (t j : ℂ)) ∈ larger → t ∈ C1.ordinaryDomain)
    (h2 : (fun j => (t j : ℂ)) ∈ larger → t ∈ C2.ordinaryDomain)
    (hroom : (fun j => (t j : ℂ)) ∈ larger) :
    t ∈ (sumPacketCore C1 C2 hfree hlift).ordinaryDomain :=
  ⟨h1 hroom, h2 hroom⟩

/-- The shared working room of a sum plan meets the sum ordinary domain
when each input meets that same room. Source: `04-calculus.tex:34–42,184–205`. -/
theorem sumPacketCore_plan_ordinary_room
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (P1 : PlannedPacketRequest C1 R)
    (P2 : PlannedPacketRequest C2 R)
    (hwork : P2.working = P1.working)
    (hcut : ∀ t (ht : t ∈ P1.working.transitions),
      (P1.truncation t ht).cutoff =
        (P2.truncation t (hwork.symm ▸ ht)).cutoff)
    (room1 : ∀ t : Space n,
      (fun j => (t j : ℂ)) ∈ P1.working.ordinary.larger → t ∈ C1.ordinaryDomain)
    (room2 : ∀ t : Space n,
      (fun j => (t j : ℂ)) ∈ P2.working.ordinary.larger → t ∈ C2.ordinaryDomain)
    (t : Space n)
    (hroom : (fun j => (t j : ℂ)) ∈
      (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).working.ordinary.larger) :
    t ∈ (sumPacketCore C1 C2 hfree hlift).ordinaryDomain := by
  have hW :
      (sumPacketCore_plan C1 C2 hfree hlift R P1 P2 hwork hcut).working = P1.working := rfl
  rw [hW] at hroom
  have h2 : (fun j => (t j : ℂ)) ∈ P1.working.ordinary.larger → t ∈ C2.ordinaryDomain := by
    intro h
    exact room2 t (by rw [hwork]; exact h)
  exact sumPacketCore_ordinary_room C1 C2 hfree hlift (room1 t) h2 hroom

/-- Targets of the first core remain targets of the sum once every anchor
lies in the second real domain. The logarithm, the background, and the flag
stay the first target's. The central representative is the sum's real
central. Packet data is not assembled.
Source: `04-calculus.tex:184–205`; `03-separation.tex:78–112`. -/
def sumPacketCore_targets
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (T : PacketTargets C1 R)
    (hsub : ∀ q, T.point q ∈ C2.realDomain) :
    PacketTargets (sumPacketCore C1 C2 hfree hlift) R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := fun q => ⟨T.point_admissible q, hsub q⟩
  lift := T.lift
  lift_real := by
    intro q
    have hre : (sumPacketCore C1 C2 hfree hlift).realLift (T.point q) =
        C1.realLift (T.point q) := rfl
    rw [hre]
    exact T.lift_real q
  central := by
    intro q
    have hx : T.point q ∈ (sumPacketCore C1 C2 hfree hlift).realDomain :=
      ⟨T.point_admissible q, hsub q⟩
    have hreal := (sumPacketCore C1 C2 hfree hlift).realCentral (T.point q) hx
    have hre : (sumPacketCore C1 C2 hfree hlift).realLift (T.point q) =
        C1.realLift (T.point q) := rfl
    rw [hre] at hreal
    exact (T.lift_real q).symm ▸ hreal
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

/-- Independent jets add on an open room where both functions are smooth.
Source: `04-calculus.tex:184–196,351–403`. -/
theorem complexIndependentJet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ word : List (ComplexDerivativeSlot d), ∀ x ∈ U,
      complexIndependentJet word (f + g) x =
        complexIndependentJet word f x + complexIndependentJet word g x
  | [], _, _ => rfl
  | slot :: word, x, hx => by
    obtain ⟨j, imaginary⟩ := slot
    have hsmoothF := independentJet_smooth hU hf word
    have hsmoothG := independentJet_smooth hU hg word
    rw [complexIndependentJet, complexIndependentJet, complexIndependentJet]
    have heq : complexIndependentJet word (f + g) =ᶠ[𝓝 x]
        complexIndependentJet word f + complexIndependentJet word g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexIndependentJet_add hU hf hg word y hy
    let dir : ℂ := if imaginary = true then Complex.I else 1
    change (fderiv ℝ (complexIndependentJet word (f + g)) x) (Pi.single j dir) =
      (fderiv ℝ (complexIndependentJet word f) x) (Pi.single j dir) +
        (fderiv ℝ (complexIndependentJet word g) x) (Pi.single j dir)
    rw [heq.fderiv_eq, fderiv_add
      ((hsmoothF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hsmoothG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    rfl

/-- The jet of a summed representative is the sum of the jets, on the
intersection of the two rooms. -/
theorem sumLifted_jet {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    (r : SumRepresentative g1 g2) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ (sumLifted g1 g2).domain r) :
    complexIndependentJet word ((sumLifted g1 g2).value r) x =
      complexIndependentJet word (g1.value r.left) x +
        complexIndependentJet word (g2.value r.right) x := by
  unfold sumLifted
  exact complexIndependentJet_add
    ((g1.domain_open r.left).inter (g2.domain_open r.right))
    ((g1.smooth r.left).mono inter_subset_left)
    ((g2.smooth r.right).mono inter_subset_right) word x hx

#print axioms sumPacketCore
#print axioms sumPacketCore_central
#print axioms sumPacketCore_raw
#print axioms sumPacketCore_realFunction
#print axioms sumFlag_agreement
#print axioms sumCoreOfFlags
#print axioms sumCoreOfFlags_realValue
#print axioms sumCoreOfFlags_flagCarriers
#print axioms sumCoreOfFlags_realFunction_im
#print axioms sumCoreOfFlags_regimeWitness
#print axioms sumPacketCore_plan
#print axioms sumPacketCore_plan_working
#print axioms sumPacketCore_plan_comparisons
#print axioms sumPacketCore_plan_covers
#print axioms sumPacketCore_plan_retainedJoins
#print axioms sumPacketCore_plan_extension
#print axioms sumPacketCore_ordinary_room
#print axioms sumPacketCore_plan_ordinary_room
#print axioms sumPacketCore_targets
#print axioms complexIndependentJet_add
#print axioms sumLifted_jet

/-- A sum raises the logarithmic norm by at most `log 2` above the larger
summand. The later jet bound absorbs that shift on a controlled family.
Source: `04-calculus.tex:184–196`. -/
theorem logPlusNorm_add (z w : ℂ) :
    logPlusNorm (z + w) ≤ Real.log 2 + max (logPlusNorm z) (logPlusNorm w) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hsum : ‖z + w‖ ≤ 2 * max ‖z‖ ‖w‖ := by
    calc
      ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
      _ ≤ max ‖z‖ ‖w‖ + max ‖z‖ ‖w‖ :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖z‖ ‖w‖ := by ring
  have henvelope : (1 : ℝ) ≤ max (max 1 ‖z‖) (max 1 ‖w‖) :=
    le_trans (le_max_left (1 : ℝ) ‖z‖) (le_max_left _ _)
  set E : ℝ := max (max 1 ‖z‖) (max 1 ‖w‖)
  have hbound : max (1 : ℝ) ‖z + w‖ ≤ 2 * E := by
    refine max_le ?_ ?_
    · exact le_trans henvelope (by nlinarith [henvelope])
    · exact le_trans hsum (mul_le_mul_of_nonneg_left
        (max_le
          (le_trans (le_max_right (1 : ℝ) ‖z‖) (le_max_left (max 1 ‖z‖) (max 1 ‖w‖)))
          (le_trans (le_max_right (1 : ℝ) ‖w‖) (le_max_right (max 1 ‖z‖) (max 1 ‖w‖))))
        htwo.le)
  have hposL : (0 : ℝ) < max 1 ‖z + w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hposR : (0 : ℝ) < 2 * max (max 1 ‖z‖) (max 1 ‖w‖) :=
    mul_pos htwo (lt_of_lt_of_le zero_lt_one henvelope)
  have hlog := Real.log_le_log hposL hbound
  have hsplit := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one henvelope))
  have hmax : Real.log (max (max 1 ‖z‖) (max 1 ‖w‖)) =
      max (logPlusNorm z) (logPlusNorm w) := by
    have hlogMax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        Real.log (max a b) = max (Real.log a) (Real.log b) := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab, max_eq_right (Real.log_le_log ha hab)]
      · rw [max_eq_left hab, max_eq_left (Real.log_le_log hb hab)]
    have hz : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw : 0 < max (1 : ℝ) ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    simpa [logPlusNorm] using hlogMax hz hw
  calc
    logPlusNorm (z + w) = Real.log (max 1 ‖z + w‖) := rfl
    _ ≤ Real.log (2 * max (max 1 ‖z‖) (max 1 ‖w‖)) := hlog
    _ = Real.log 2 + Real.log (max (max 1 ‖z‖) (max 1 ‖w‖)) := hsplit
    _ = Real.log 2 + max (logPlusNorm z) (logPlusNorm w) := by rw [hmax]

#print axioms logPlusNorm_add

/-- The jet of a summed representative raises the logarithmic norm by at
most `log 2` above the larger summand. -/
theorem sumLifted_logPlusNorm {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    (r : SumRepresentative g1 g2) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ (sumLifted g1 g2).domain r) :
    logPlusNorm (complexIndependentJet word ((sumLifted g1 g2).value r) x) ≤
      Real.log 2 +
        max (logPlusNorm (complexIndependentJet word (g1.value r.left) x))
          (logPlusNorm (complexIndependentJet word (g2.value r.right) x)) := by
  rw [sumLifted_jet r word hx]
  exact logPlusNorm_add _ _

/-- An additive `log 2` is absorbed by a larger multiple once the scale is
at least one and the exceptional term is nonnegative. The response chooses
that multiple after the request. Source: `04-calculus.tex:59–77,184–196`. -/
theorem logPlusNorm_growth_absorb {K S E : ℝ} (hE : 0 ≤ E) (hS : (1 : ℝ) ≤ S)
    {z w : ℂ} (hz : logPlusNorm z ≤ K * S + K * E) (hw : logPlusNorm w ≤ K * S + K * E) :
    logPlusNorm (z + w) ≤ (K + Real.log 2) * S + (K + Real.log 2) * E := by
  have hKL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have henv : max (logPlusNorm z) (logPlusNorm w) ≤ K * S + K * E := max_le hz hw
  have hone : (1 : ℝ) ≤ S + E := le_trans hS (le_add_of_nonneg_right hE)
  have hmul : Real.log 2 * 1 ≤ Real.log 2 * (S + E) :=
    mul_le_mul_of_nonneg_left hone hKL
  have habs : Real.log 2 + (K * S + K * E) ≤
      (K + Real.log 2) * S + (K + Real.log 2) * E := by
    have hL : K * S + K * E = K * (S + E) := by ring
    have hR : (K + Real.log 2) * S + (K + Real.log 2) * E =
        (K + Real.log 2) * (S + E) := by ring
    rw [hL, hR]
    linarith [hmul]
  calc
    logPlusNorm (z + w) ≤ Real.log 2 + max (logPlusNorm z) (logPlusNorm w) :=
      logPlusNorm_add z w
    _ ≤ Real.log 2 + (K * S + K * E) := add_le_add le_rfl henv
    _ ≤ (K + Real.log 2) * S + (K + Real.log 2) * E := habs

/-- Two input constants are absorbed together: the sum uses the larger one,
plus `log 2`, on the same scale and exceptional term. -/
theorem logPlusNorm_growth_absorb_max {K1 K2 S E : ℝ}
    (hE : 0 ≤ E) (hS : (1 : ℝ) ≤ S) {z w : ℂ}
    (hz : logPlusNorm z ≤ K1 * S + K1 * E) (hw : logPlusNorm w ≤ K2 * S + K2 * E) :
    logPlusNorm (z + w) ≤
      (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * E := by
  have hS0 : 0 ≤ S := le_trans (zero_le_one) hS
  refine logPlusNorm_growth_absorb hE hS ?_ ?_
  · calc
      logPlusNorm z ≤ K1 * S + K1 * E := hz
      _ ≤ max K1 K2 * S + max K1 K2 * E :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left K1 K2) hS0)
          (mul_le_mul_of_nonneg_right (le_max_left K1 K2) hE)
  · calc
      logPlusNorm w ≤ K2 * S + K2 * E := hw
      _ ≤ max K1 K2 * S + max K1 K2 * E :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right K1 K2) hS0)
          (mul_le_mul_of_nonneg_right (le_max_right K1 K2) hE)

/-- On a band room, the complex scale's real part is at least one once the
real scale dominates the fixed buffer denominator. A response threshold can
ask for that dominance before choosing the jet bound.
Source: `04-calculus.tex:59–77`. -/
theorem bandScale_re_ge_one {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain)
    (hdom : (1 + P.referenceLog i z.re) ^ G.bufferPower ≤ P.scale i z.re) :
    (1 : ℝ) ≤ ((G.determination sign j).scale i z).re := by
  have hzdom : (G.room sign j).start < z.re ∧
      (G.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (G.room sign j).upper z.re := by
    simpa [BandRoom.domain] using hz
  have hpos : 0 < 1 + P.referenceLog i z.re := by
    linarith [G.reference_positive sign j i z.re hzdom.1]
  have hden : 0 < (1 + P.referenceLog i z.re) ^ G.bufferPower := pow_pos hpos _
  have hdiv : (1 + P.referenceLog i z.re) ^ G.bufferPower /
      (1 + P.referenceLog i z.re) ^ G.bufferPower ≤
      P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_le_div_of_nonneg_right hdom hden.le
  calc
    (1 : ℝ) = (1 + P.referenceLog i z.re) ^ G.bufferPower /
        (1 + P.referenceLog i z.re) ^ G.bufferPower :=
      (div_self (ne_of_gt hden)).symm
    _ ≤ P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower := hdiv
    _ ≤ ((G.determination sign j).scale i z).re := G.retained_buffer sign j i z hji hz

/-- A seed evaluation of a summed raw function raises the logarithmic norm
by at most `log 2` above the larger summand jet. The representative is the
one the evaluation uses at that path point.
Source: `04-calculus.tex:184–196`. -/
theorem sumEvaluation_logPlusNorm {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation (sumLifted g1 g2) D input) {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot d))
    (r : RepresentativeAt (sumLifted g1 g2) E.lift (input z)) :
    logPlusNorm (E.jet word z) ≤
      Real.log 2 +
        max (logPlusNorm (complexIndependentJet word
            (g1.value r.representative.left) (input z)))
          (logPlusNorm (complexIndependentJet word
            (g2.value r.representative.right) (input z))) := by
  rw [evaluation_jet_at_representative E hz r word]
  exact sumLifted_logPlusNorm r.representative word r.contains

/-- `log 2` above the larger summand bound is absorbed once the scale is at
least one. Source: `04-calculus.tex:59–77,184–196`. -/
theorem logPlusNorm_envelope_absorb {K1 K2 S E a b : ℝ}
    (hE : 0 ≤ E) (hS : (1 : ℝ) ≤ S) (ha : a ≤ K1 * S + K1 * E) (hb : b ≤ K2 * S + K2 * E) :
    Real.log 2 + max a b ≤
      (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * E := by
  have hS0 : 0 ≤ S := le_trans zero_le_one hS
  have hKL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hone : (1 : ℝ) ≤ S + E := le_trans hS (le_add_of_nonneg_right hE)
  have hmul : Real.log 2 * 1 ≤ Real.log 2 * (S + E) := mul_le_mul_of_nonneg_left hone hKL
  have hmax : max a b ≤ max K1 K2 * S + max K1 K2 * E :=
    max_le
      (ha.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left K1 K2) hS0)
        (mul_le_mul_of_nonneg_right (le_max_left K1 K2) hE)))
      (hb.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right K1 K2) hS0)
        (mul_le_mul_of_nonneg_right (le_max_right K1 K2) hE)))
  have habs : Real.log 2 + (max K1 K2 * S + max K1 K2 * E) ≤
      (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * E := by
    have hL : max K1 K2 * S + max K1 K2 * E = max K1 K2 * (S + E) := by ring
    have hR : (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * E =
        (max K1 K2 + Real.log 2) * (S + E) := by ring
    rw [hL, hR]
    linarith [hmul]
  exact (add_le_add le_rfl hmax).trans habs

/-- On a scale at least one, the evaluated sum obeys the absorbed jet bound
of the two summands. Source: `04-calculus.tex:59–77,184–196`. -/
theorem sumEvaluation_growth {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation (sumLifted g1 g2) D input) {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot d))
    (r : RepresentativeAt (sumLifted g1 g2) E.lift (input z))
    {K1 K2 S Exc : ℝ} (hExc : 0 ≤ Exc) (hS : (1 : ℝ) ≤ S)
    (h1 : logPlusNorm (complexIndependentJet word (g1.value r.representative.left) (input z)) ≤
      K1 * S + K1 * Exc)
    (h2 : logPlusNorm (complexIndependentJet word (g2.value r.representative.right) (input z)) ≤
      K2 * S + K2 * Exc) :
    logPlusNorm (E.jet word z) ≤
      (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * Exc :=
  (sumEvaluation_logPlusNorm E hz word r).trans (logPlusNorm_envelope_absorb hExc hS h1 h2)

/-- The left summand of a summed representative has the same ambient jet as
any representative of that summand at the same tag and point. -/
theorem summand_jet_eq_left {d : ℕ} {g1 g2 : LiftedFunction Tag d} {lift : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt (sumLifted g1 g2) lift x)
    (s : RepresentativeAt g1 lift x) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g1.value r.representative.left) x =
      complexIndependentJet word (g1.value s.representative) x :=
  representative_jet_eq g1
    { representative := r.representative.left
      contains := r.contains.1
      same_lift := r.same_lift }
    s word

/-- The right summand of a summed representative has the same ambient jet as
any representative of that summand at the same tag and point. -/
theorem summand_jet_eq_right {d : ℕ} {g1 g2 : LiftedFunction Tag d} {lift : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt (sumLifted g1 g2) lift x)
    (s : RepresentativeAt g2 lift x) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g2.value r.representative.right) x =
      complexIndependentJet word (g2.value s.representative) x :=
  representative_jet_eq g2
    { representative := r.representative.right
      contains := r.contains.2
      same_lift := r.representative.tag_eq.symm.trans r.same_lift }
    s word

/-- Input evaluations at the summed tag and the same path input supply the
jet bound of the sum. The scale must be at least one.
Source: `04-calculus.tex:59–77,184–196`. -/
theorem sumEvaluation_growth_of_inputs {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation (sumLifted g1 g2) D input)
    (E1 : LiftedEvaluation g1 D1 input) (E2 : LiftedEvaluation g2 D2 input)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1) (hz2 : z ∈ D2)
    (hlift1 : E1.lift = E.lift) (hlift2 : E2.lift = E.lift)
    (word : List (ComplexDerivativeSlot d))
    (r : RepresentativeAt (sumLifted g1 g2) E.lift (input z))
    {K1 K2 S Exc : ℝ} (hExc : 0 ≤ Exc) (hS : (1 : ℝ) ≤ S)
    (h1 : logPlusNorm (E1.jet word z) ≤ K1 * S + K1 * Exc)
    (h2 : logPlusNorm (E2.jet word z) ≤ K2 * S + K2 * Exc) :
    logPlusNorm (E.jet word z) ≤
      (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * Exc := by
  obtain ⟨_W1, s1, _, hW1, htag1, hlocal1⟩ := E1.locally_represented z hz1
  obtain ⟨_W2, s2, _, hW2, htag2, hlocal2⟩ := E2.locally_represented z hz2
  have hmem1 : input z ∈ g1.domain s1 := (hlocal1 z ⟨hW1, hz1⟩).1
  have hmem2 : input z ∈ g2.domain s2 := (hlocal2 z ⟨hW2, hz2⟩).1
  let hs1 : RepresentativeAt g1 E1.lift (input z) := ⟨s1, hmem1, htag1⟩
  let hs2 : RepresentativeAt g2 E2.lift (input z) := ⟨s2, hmem2, htag2⟩
  let hr1 : RepresentativeAt g1 E.lift (input z) := ⟨s1, hmem1, hlift1 ▸ htag1⟩
  let hr2 : RepresentativeAt g2 E.lift (input z) := ⟨s2, hmem2, hlift2 ▸ htag2⟩
  have hjet1 : E1.jet word z =
      complexIndependentJet word (g1.value r.representative.left) (input z) :=
    (evaluation_jet_at_representative E1 hz1 hs1 word).trans
      (summand_jet_eq_left r hr1 word).symm
  have hjet2 : E2.jet word z =
      complexIndependentJet word (g2.value r.representative.right) (input z) :=
    (evaluation_jet_at_representative E2 hz2 hs2 word).trans
      (summand_jet_eq_right r hr2 word).symm
  rw [hjet1] at h1
  rw [hjet2] at h2
  exact sumEvaluation_growth E hz word r hExc hS h1 h2

/-- The entering exceptional constant is zero on the first band and a
logarithm of a positive anchor afterwards. Source: `03-separation.tex:96–105`. -/
theorem enteringExceptional_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  by_cases h : 0 < j.val
  · have hex : 0 ≤ P.exceptional ⟨j.val - 1, by omega⟩ := by
      cases hanchor : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
      | none =>
        simp only [FreePath.exceptional, hanchor]
        exact zero_le_one
      | some x =>
        have hx : 0 < x := P.uncapped_positive _ x hanchor
        simp only [FreePath.exceptional, hanchor]
        exact Real.log_nonneg (by linarith)
    simpa [FreePath.enteringExceptional, h] using hex
  · simp [FreePath.enteringExceptional, h]

/-- Two evaluations of one lifted function, at the same tag and the same
path point, have the same independent jets. -/
theorem sameLift_jet_eq {d : ℕ} {g : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g D1 input) (E2 : LiftedEvaluation g D2 input)
    {z : ℂ} (hz1 : z ∈ D1) (hz2 : z ∈ D2) (hlift : E1.lift = E2.lift)
    (word : List (ComplexDerivativeSlot d)) :
    E1.jet word z = E2.jet word z := by
  obtain ⟨_W1, s1, _, hW1, htag1, hlocal1⟩ := E1.locally_represented z hz1
  obtain ⟨_W2, s2, _, hW2, htag2, hlocal2⟩ := E2.locally_represented z hz2
  have hmem1 : input z ∈ g.domain s1 := (hlocal1 z ⟨hW1, hz1⟩).1
  have hmem2 : input z ∈ g.domain s2 := (hlocal2 z ⟨hW2, hz2⟩).1
  let r1 : RepresentativeAt g E1.lift (input z) := ⟨s1, hmem1, htag1⟩
  let r2 : RepresentativeAt g E2.lift (input z) := ⟨s2, hmem2, htag2⟩
  let r2' : RepresentativeAt g E1.lift (input z) := ⟨s2, hmem2, hlift ▸ htag2⟩
  have hjet1 : E1.jet word z =
      complexIndependentJet word (g.value r1.representative) (input z) :=
    evaluation_jet_at_representative E1 hz1 r1 word
  have hjet2 : E2.jet word z =
      complexIndependentJet word (g.value r2.representative) (input z) :=
    evaluation_jet_at_representative E2 hz2 r2 word
  exact hjet1.trans ((representative_jet_eq g r1 r2' word).trans hjet2.symm)

/-- A requested raw jet of the sum core obeys the absorbed bound of the two
input raw jets on the same test, once the complex scale is at least one.
Source: `04-calculus.tex:59–77,184–205`. -/
theorem sumPacketCore_raw_growth (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hS : (1 : ℝ) ≤ ((T.geometry.determination sign j).scale j z).re)
    {K1 K2 : ℝ}
    (h1 : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * ((T.geometry.determination sign j).scale j z).re +
        K1 * T.path.enteringExceptional j)
    (h2 : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K2 * ((T.geometry.determination sign j).scale j z).re +
        K2 * T.path.enteringExceptional j) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      (max K1 K2 + Real.log 2) * ((T.geometry.determination sign j).scale j z).re +
        (max K1 K2 + Real.log 2) * T.path.enteringExceptional j := by
  have hzE : z ∈ E.domain sign ⟨j.castSucc, α⟩ := covered.1
  have hz1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩ := covered.2.1
  have hz2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩ := covered.2.2
  obtain ⟨_W, s, _, hW, htag, hlocal⟩ :=
    (E.raw sign ⟨j.castSucc, α⟩).locally_represented z hzE
  have hpt : T.input z ∈
      ((sumPacketCore C1 C2 hfree hlift).raw sign ⟨j.castSucc, α⟩).domain s :=
    (hlocal z ⟨hW, hzE⟩).1
  let r : RepresentativeAt
      ((sumPacketCore C1 C2 hfree hlift).raw sign ⟨j.castSucc, α⟩)
      (E.raw sign ⟨j.castSucc, α⟩).lift (T.input z) := ⟨s, hpt, htag⟩
  exact sumEvaluation_growth_of_inputs (E.raw sign ⟨j.castSucc, α⟩)
    (E1.raw sign ⟨j.castSucc, α⟩) (E2.raw sign ⟨j.castSucc, α⟩)
    hzE hz1 hz2 hlift1 hlift2 word r
    (enteringExceptional_nonneg T.path j) hS h1 h2

/-- Requested raw jets of the sum, with a free scale and exceptional term.
The scale must be at least one. Source: `04-calculus.tex:59–77,184–205`. -/
theorem sumPacketCore_raw_bound (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    {K1 K2 S Exc : ℝ} (hExc : 0 ≤ Exc) (hS : (1 : ℝ) ≤ S)
    (h1 : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤ K1 * S + K1 * Exc)
    (h2 : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤ K2 * S + K2 * Exc) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      (max K1 K2 + Real.log 2) * S + (max K1 K2 + Real.log 2) * Exc := by
  have hzE : z ∈ E.domain sign ⟨j.castSucc, α⟩ := covered.1
  have hz1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩ := covered.2.1
  have hz2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩ := covered.2.2
  obtain ⟨_W, s, _, hW, htag, hlocal⟩ :=
    (E.raw sign ⟨j.castSucc, α⟩).locally_represented z hzE
  have hpt : T.input z ∈
      ((sumPacketCore C1 C2 hfree hlift).raw sign ⟨j.castSucc, α⟩).domain s :=
    (hlocal z ⟨hW, hzE⟩).1
  let r : RepresentativeAt
      ((sumPacketCore C1 C2 hfree hlift).raw sign ⟨j.castSucc, α⟩)
      (E.raw sign ⟨j.castSucc, α⟩).lift (T.input z) := ⟨s, hpt, htag⟩
  exact sumEvaluation_growth_of_inputs (E.raw sign ⟨j.castSucc, α⟩)
    (E1.raw sign ⟨j.castSucc, α⟩) (E2.raw sign ⟨j.castSucc, α⟩)
    hzE hz1 hz2 hlift1 hlift2 word r hExc hS h1 h2

/-- On the near side the exceptional term is absent, so the absorbed bound
is a multiple of the scale alone. Source: `04-calculus.tex:59–77,184–196`. -/
theorem sumPacketCore_raw_side (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).nearSide)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hS : (1 : ℝ) ≤ ((T.geometry.determination sign j).scale j z).re)
    {K1 K2 : ℝ}
    (h1 : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * ((T.geometry.determination sign j).scale j z).re)
    (h2 : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K2 * ((T.geometry.determination sign j).scale j z).re) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      (max K1 K2 + Real.log 2) *
        ((T.geometry.determination sign j).scale j z).re := by
  have h1' : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * ((T.geometry.determination sign j).scale j z).re + K1 * 0 := by
    simpa [mul_zero, add_zero] using h1
  have h2' : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K2 * ((T.geometry.determination sign j).scale j z).re + K2 * 0 := by
    simpa [mul_zero, add_zero] using h2
  have hbound := sumPacketCore_raw_bound C1 C2 hfree hlift E E1 E2 hmem hlift1 hlift2
    word hz.1 covered (le_refl (0 : ℝ)) hS h1' h2'
  simpa [mul_zero, add_zero] using hbound

/-- The same raw bound, once the real scale dominates the fixed buffer
denominator. Source: `04-calculus.tex:59–77,184–205`. -/
theorem sumPacketCore_raw_growth_of_domination (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hdom : (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower ≤
      T.path.scale j z.re)
    {K1 K2 : ℝ}
    (h1 : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * ((T.geometry.determination sign j).scale j z).re +
        K1 * T.path.enteringExceptional j)
    (h2 : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K2 * ((T.geometry.determination sign j).scale j z).re +
        K2 * T.path.enteringExceptional j) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      (max K1 K2 + Real.log 2) * ((T.geometry.determination sign j).scale j z).re +
        (max K1 K2 + Real.log 2) * T.path.enteringExceptional j :=
  sumPacketCore_raw_growth C1 C2 hfree hlift E E1 E2 hmem hlift1 hlift2 word hz covered
    (bandScale_re_ge_one T.geometry (le_refl j) hz hdom) h1 h2

/-- Background jets of the sum are the first summand's background jets.
The sum core keeps that background. Source: `04-calculus.tex:184–205,245–277`. -/
theorem sumPacketCore_background_jet (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.background sign j l).jet word z = (E1.background sign j l).jet word z :=
  sameLift_jet_eq (E.background sign j l) (E1.background sign j l) hz hz
    ((E.background_lift sign j l).trans
      (hliftj.trans (E1.background_lift sign j l).symm)) word

/-- Logarithm jets of the sum are the first summand's logarithm jets. -/
theorem sumPacketCore_logarithm_jet (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.logarithm sign j l).jet word z = (E1.logarithm sign j l).jet word z :=
  sameLift_jet_eq (E.logarithm sign j l) (E1.logarithm sign j l) hz hz
    ((E.logarithm_lift sign j l).trans
      (hliftj.trans (E1.logarithm_lift sign j l).symm)) word

/-- Background-tree jets of the sum are the first summand's background-tree
jets at the same band lift. -/
theorem sumPacketCore_backgroundRaw_jet (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) {z : ℂ}
    (hz : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
      (E1.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z :=
  sameLift_jet_eq (E.backgroundRaw l sign ⟨j.castSucc, α⟩)
    (E1.backgroundRaw l sign ⟨j.castSucc, α⟩) hz hz1
    ((E.backgroundRaw_lift l sign j α).trans
      (hliftj.trans (E1.backgroundRaw_lift l sign j α).symm)) word

/-- A background-tree bound of the first summand is a bound of the sum.
The constant does not pick up `log 2`. Source: `04-calculus.tex:245–277`. -/
theorem sumPacketCore_backgroundRaw_bound (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) {z : ℂ}
    (hz : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) {bound : ℝ}
    (h1 : logPlusNorm ((E1.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ bound) :
    logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ bound := by
  rw [sumPacketCore_backgroundRaw_jet C1 C2 hfree hlift E E1 l sign j α hz hz1 hliftj word]
  exact h1

/-- Cutoff jets of the sum are the first summand's cutoff jets at the same tag. -/
theorem sumPacketCore_cutoff_jet (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (c : (sumPacketCore C1 C2 hfree hlift).Cutoff)
    {z : ℂ} (hz : z ∈ E.cutoffDomain c) (hz1 : z ∈ E1.cutoffDomain c)
    (hliftc : (E.cutoff c).lift = (E1.cutoff c).lift)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.cutoff c).jet word z = (E1.cutoff c).jet word z :=
  sameLift_jet_eq (E.cutoff c) (E1.cutoff c) hz hz1 hliftc word

/-- A column safe for both inputs is safe for the sum, with constant
`max K1 K2 + log 2`, once the complex scale is at least one at the ready
points of that column. The abscissa is shared. The scale floor is not claimed
on the rest of the room. Source: `03-separation.tex:149–172`;
`04-calculus.tex:59–77,184–196`. -/
theorem sumPacketCore_safeColumn (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (H : RateThreshold m) {K1 K2 u : ℝ}
    (hS : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      H.Ready T.path z.re → (1 : ℝ) ≤ ((T.geometry.determination sign j).scale j z).re)
    (cover : ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
      T.InWindow H z.re → T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hbg : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
      RequestedBackgroundLabel R sign j α l → z ∈ (T.geometry.room sign j).domain →
        T.InWindow H z.re → T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
        z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ ∧
          z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hlift1 : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hliftj : ∀ (sign : Bool) (j : Fin m), E.lift sign j = E1.lift sign j)
    (hC1 : SafeColumn E1 H K1 u) (hC2 : SafeColumn E2 H K2 u) :
    SafeColumn E H (max K1 K2 + Real.log 2) u := by
  have hraw : ∀ (sign : Bool) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      z ∈ (T.geometry.room sign j).domain → T.InWindow H z.re →
      logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K1 * ((T.geometry.determination sign j).scale j z).re →
      logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K2 * ((T.geometry.determination sign j).scale j z).re →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        (max K1 K2 + Real.log 2) * ((T.geometry.determination sign j).scale j z).re := by
    intro sign j α word z hd hzdom hready h1 h2
    have hmem := hd.requestedMainLabel
    have h1' : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K1 * ((T.geometry.determination sign j).scale j z).re + K1 * 0 := by
      simpa [mul_zero, add_zero] using h1
    have h2' : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K2 * ((T.geometry.determination sign j).scale j z).re + K2 * 0 := by
      simpa [mul_zero, add_zero] using h2
    have hbound := sumPacketCore_raw_bound C1 C2 hfree hlift E E1 E2 hmem
      (hlift1 sign j α hmem) (hlift2 sign j α hmem) word hzdom (cover sign j α z hready hd) (le_refl (0 : ℝ))
      (hS sign j z hzdom hready.2) h1' h2'
    simpa [mul_zero, add_zero] using hbound
  have hback : ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
      (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      RequestedBackgroundLabel R sign j α l →
      z ∈ (T.geometry.room sign j).domain → T.InWindow H z.re →
      T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm ((E1.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        K1 * ((T.geometry.determination sign j).scale j z).re →
      logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        (max K1 K2 + Real.log 2) *
          ((T.geometry.determination sign j).scale j z).re := by
    intro sign j α l word z hreq hzdom hready hd h1
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hK : K1 ≤ max K1 K2 + Real.log 2 :=
      le_trans (le_max_left K1 K2) (le_add_of_nonneg_right hlog)
    have hup : K1 * ((T.geometry.determination sign j).scale j z).re ≤
        (max K1 K2 + Real.log 2) * ((T.geometry.determination sign j).scale j z).re :=
      mul_le_mul_of_nonneg_right hK (le_trans zero_le_one (hS sign j z hzdom hready.2))
    obtain ⟨hzE, hz1⟩ := hbg l sign j α z hreq hzdom hready hd
    exact sumPacketCore_backgroundRaw_bound C1 C2 hfree hlift E E1 l sign j α hzE hz1
      (hliftj sign j) word (h1.trans hup)
  refine {
    growth := ?_
    entering := ?_
    background_growth := ?_
    background_entering := ?_ }
  · intro sign j α word hword z hzdom hzre hready hd
    exact hraw sign j α word z hd hzdom.1 hready
      (hC1.growth sign j α word hword z hzdom hzre hready hd)
      (hC2.growth sign j α word hword z hzdom hzre hready hd)
  · intro sign j hpos α he word hword z hcollar hzdom hready hd hwindow
    exact hraw sign j α word z hd hzdom hready
      (hC1.entering sign j hpos α he word hword z hcollar hzdom hready hd hwindow)
      (hC2.entering sign j hpos α he word hword z hcollar hzdom hready hd hwindow)
  · intro sign j α l hreq word hword z hzdom hzre hready hd
    exact hback sign j α l word z hreq hzdom.1 hready hd
      (hC1.background_growth sign j α l hreq word hword z hzdom hzre hready hd)
  · intro sign j hpos α l hreq he word hword z hcollar hzdom hready hd hwindow
    exact hback sign j α l word z hreq hzdom hready hd
      (hC1.background_entering sign j hpos α l hreq he word hword z hcollar hzdom
        hready hd hwindow)

/-- A raw jet of the sum is the sum of the input raw jets at the same tag
and the same path point. Source: `04-calculus.tex:184–196`. -/
theorem sumPacketCore_raw_jet_add (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (hz : z ∈ E.domain sign α) (hz1 : z ∈ E1.domain sign α) (hz2 : z ∈ E2.domain sign α)
    (hlift1 : (E1.raw sign α).lift = (E.raw sign α).lift)
    (hlift2 : (E2.raw sign α).lift = (E.raw sign α).lift)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign α).jet word z =
      (E1.raw sign α).jet word z + (E2.raw sign α).jet word z := by
  obtain ⟨_W, s, _, hW, htag, hlocal⟩ := (E.raw sign α).locally_represented z hz
  have hpt : T.input z ∈ ((sumPacketCore C1 C2 hfree hlift).raw sign α).domain s :=
    (hlocal z ⟨hW, hz⟩).1
  let r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α)
      (E.raw sign α).lift (T.input z) := ⟨s, hpt, htag⟩
  obtain ⟨_W1, s1, _, hW1, htag1, hlocal1⟩ := (E1.raw sign α).locally_represented z hz1
  obtain ⟨_W2, s2, _, hW2, htag2, hlocal2⟩ := (E2.raw sign α).locally_represented z hz2
  have hmem1 : T.input z ∈ (C1.raw sign α).domain s1 := (hlocal1 z ⟨hW1, hz1⟩).1
  have hmem2 : T.input z ∈ (C2.raw sign α).domain s2 := (hlocal2 z ⟨hW2, hz2⟩).1
  let hs1 : RepresentativeAt (C1.raw sign α) (E1.raw sign α).lift (T.input z) :=
    ⟨s1, hmem1, htag1⟩
  let hs2 : RepresentativeAt (C2.raw sign α) (E2.raw sign α).lift (T.input z) :=
    ⟨s2, hmem2, htag2⟩
  let hr1 : RepresentativeAt (C1.raw sign α) (E.raw sign α).lift (T.input z) :=
    ⟨s1, hmem1, hlift1 ▸ htag1⟩
  let hr2 : RepresentativeAt (C2.raw sign α) (E.raw sign α).lift (T.input z) :=
    ⟨s2, hmem2, hlift2 ▸ htag2⟩
  have hjet1 : (E1.raw sign α).jet word z =
      complexIndependentJet word ((C1.raw sign α).value r.representative.left) (T.input z) :=
    (evaluation_jet_at_representative (E1.raw sign α) hz1 hs1 word).trans
      (summand_jet_eq_left r hr1 word).symm
  have hjet2 : (E2.raw sign α).jet word z =
      complexIndependentJet word ((C2.raw sign α).value r.representative.right) (T.input z) :=
    (evaluation_jet_at_representative (E2.raw sign α) hz2 hs2 word).trans
      (summand_jet_eq_right r hr2 word).symm
  rw [evaluation_jet_at_representative (E.raw sign α) hz r word, hjet1, hjet2]
  exact sumLifted_jet r.representative word r.contains

/-- The transition remainder of the sum is the sum of the transition
remainders, on one test, once every retained raw jet adds.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumPacketCore_transitionRemainder (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : Finset ℝ) {z : ℂ}
    (hz : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩)
    (hz2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hchild : ∀ a ∈ terms,
      z ∈ E.domain sign (PacketLabel.child j α a) ∧
        z ∈ E1.domain sign (PacketLabel.child j α a) ∧
          z ∈ E2.domain sign (PacketLabel.child j α a))
    (hliftC1 : ∀ a ∈ terms, (E1.raw sign (PacketLabel.child j α a)).lift =
      (E.raw sign (PacketLabel.child j α a)).lift)
    (hliftC2 : ∀ a ∈ terms, (E2.raw sign (PacketLabel.child j α a)).lift =
      (E.raw sign (PacketLabel.child j α a)).lift) :
    E.transitionRemainder sign j α terms z =
      E1.transitionRemainder sign j α terms z +
        E2.transitionRemainder sign j α terms z := by
  simp only [PacketEvaluation.transitionRemainder, PacketEvaluation.rawValue]
  have hparent := sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign
    ⟨j.castSucc, α⟩ hz hz1 hz2 hlift1 hlift2 []
  have hterms : ∑ a ∈ terms,
      Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
        (E.raw sign (PacketLabel.child j α a)).jet [] z =
      ∑ a ∈ terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E1.raw sign (PacketLabel.child j α a)).jet [] z +
      ∑ a ∈ terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E2.raw sign (PacketLabel.child j α a)).jet [] z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    obtain ⟨hzE, hzE1, hzE2⟩ := hchild a ha
    have hadd := sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign
      (PacketLabel.child j α a) hzE hzE1 hzE2 (hliftC1 a ha) (hliftC2 a ha) []
    rw [hadd, mul_add]
  rw [hparent, hterms]
  ring

private theorem formula_sum_eval {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = List.sum (fs.map (fun f => f.eval v x)) := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval, List.map_cons,
      List.sum_cons]
    exact congrArg (fun t => f.eval v x + t) (by simpa [PacketFormula.sum] using ih)

private theorem formula_sum_atoms {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem transition_term_atoms {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom (PacketAtom.raw sign (PacketLabel.child j α a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.raw sign (PacketLabel.child j α a) := by
  simp [PacketFormula.atoms]

private theorem mem_transition_atoms {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.transition sign j α terms).atoms ↔
      c = PacketAtom.raw sign ⟨j.castSucc, α⟩ ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.raw sign (PacketLabel.child j α t) := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (transition_term_atoms sign j α t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (transition_term_atoms sign j α t c).2 hc⟩

private theorem transition_eval {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).eval v x =
      v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.raw sign (PacketLabel.child j α a)) x)) := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg (fun t => v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x + (-1 : ℂ) * t) ?_
  rw [formula_sum_eval]
  simp only [List.map_map]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a _
  simp [PacketFormula.eval]

/-- With one shared logarithm, a transition whose raw atoms are sums splits
into the sum of the two transitions. Source: `04-calculus.tex:101–127,184–196`. -/
private theorem transition_eval_sum_add {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v v1 v2 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {y : ComplexSpace (n + k)}
    (hlog1 : v (PacketAtom.logarithm sign j j) y = v1 (PacketAtom.logarithm sign j j) y)
    (hlog2 : v (PacketAtom.logarithm sign j j) y = v2 (PacketAtom.logarithm sign j j) y)
    (hchild : ∀ a ∈ terms,
      v (PacketAtom.raw sign (PacketLabel.child j α a)) y =
        v1 (PacketAtom.raw sign (PacketLabel.child j α a)) y +
          v2 (PacketAtom.raw sign (PacketLabel.child j α a)) y) :
    List.sum (terms.map (fun a : ℝ =>
        Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) y)) *
          v (PacketAtom.raw sign (PacketLabel.child j α a)) y)) =
      List.sum (terms.map (fun a : ℝ =>
        Complex.exp ((-(a : ℂ)) * Complex.exp (v1 (PacketAtom.logarithm sign j j) y)) *
          v1 (PacketAtom.raw sign (PacketLabel.child j α a)) y)) +
        List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v2 (PacketAtom.logarithm sign j j) y)) *
            v2 (PacketAtom.raw sign (PacketLabel.child j α a)) y)) := by
  induction terms with
  | nil => simp
  | cons a terms ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun b hb => hchild b (List.mem_cons_of_mem a hb))]
    rw [hchild a (List.mem_cons_self (a := a) (l := terms)), hlog1,
      (hlog1.symm.trans hlog2).symm]
    ring

/-- A transition splits when the logarithm is shared and every raw atom is a
sum. The exponential weight is not differentiated here.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem transition_eval_add {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v v1 v2 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))}
    (hlog1 : EqOn (v (PacketAtom.logarithm sign j j))
      (v1 (PacketAtom.logarithm sign j j)) W)
    (hlog2 : EqOn (v (PacketAtom.logarithm sign j j))
      (v2 (PacketAtom.logarithm sign j j)) W)
    (hparent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      (fun y => v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y +
        v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y) W)
    (hchild : ∀ a ∈ terms, EqOn (v (PacketAtom.raw sign (PacketLabel.child j α a)))
      (fun y => v1 (PacketAtom.raw sign (PacketLabel.child j α a)) y +
        v2 (PacketAtom.raw sign (PacketLabel.child j α a)) y) W)
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    (PacketFormula.transition sign j α terms).eval v y =
      (PacketFormula.transition sign j α terms).eval v1 y +
        (PacketFormula.transition sign j α terms).eval v2 y := by
  rw [transition_eval, transition_eval, transition_eval, hparent hy]
  rw [transition_eval_sum_add sign j α terms v v1 v2 (hlog1 hy) (hlog2 hy)
    (fun a ha => hchild a ha hy)]
  ring

/-- The weighted child sum of a transition is smooth when the logarithm and
every retained child are smooth. Source: `04-calculus.tex:101–127`. -/
private theorem transition_weightSum_contDiffOn {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))}
    (hlog : ContDiffOn ℝ (⊤ : ℕ∞) (v (PacketAtom.logarithm sign j j)) W)
    (hchild : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (v (PacketAtom.raw sign (PacketLabel.child j α a))) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => List.sum (terms.map (fun a : ℝ =>
      Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) y)) *
        v (PacketAtom.raw sign (PacketLabel.child j α a)) y))) W := by
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact contDiffOn_const
  | cons a terms ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (((contDiffOn_const.mul hlog.cexp).cexp).mul
        (hchild a (List.mem_cons_self (a := a) (l := terms)))).add
      (ih (fun b hb => hchild b (List.mem_cons_of_mem a hb)))

/-- A transition evaluation is smooth when its parent, its logarithm, and every
retained child are smooth. Source: `04-calculus.tex:101–127`. -/
theorem transition_eval_contDiffOn {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))}
    (hparent : ContDiffOn ℝ (⊤ : ℕ∞) (v (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W)
    (hlog : ContDiffOn ℝ (⊤ : ℕ∞) (v (PacketAtom.logarithm sign j j)) W)
    (hchild : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (v (PacketAtom.raw sign (PacketLabel.child j α a))) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.transition sign j α terms).eval v) W := by
  have hweight := transition_weightSum_contDiffOn sign j α terms v hlog hchild
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y =>
      v (PacketAtom.raw sign ⟨j.castSucc, α⟩) y +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) y)) *
            v (PacketAtom.raw sign (PacketLabel.child j α a)) y))) W :=
    hparent.add (contDiffOn_const.mul hweight)
  exact hsmooth.congr fun y _ => transition_eval sign j α terms v y

/-- On an open set where a transition is a sum of two smooth transitions, every
independent jet splits. Source: `04-calculus.tex:101–127,351–403`. -/
theorem transition_jet_add {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v v1 v2 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hadd : EqOn ((PacketFormula.transition sign j α terms).eval v)
      (fun y => (PacketFormula.transition sign j α terms).eval v1 y +
        (PacketFormula.transition sign j α terms).eval v2 y) W)
    (h1 : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.transition sign j α terms).eval v1) W)
    (h2 : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.transition sign j α terms).eval v2) W)
    (word : List (ComplexDerivativeSlot (n + k)))
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    complexIndependentJet word ((PacketFormula.transition sign j α terms).eval v) y =
      complexIndependentJet word ((PacketFormula.transition sign j α terms).eval v1) y +
        complexIndependentJet word ((PacketFormula.transition sign j α terms).eval v2) y := by
  have hnear : (PacketFormula.transition sign j α terms).eval v =ᶠ[𝓝 y]
      (PacketFormula.transition sign j α terms).eval v1 +
        (PacketFormula.transition sign j α terms).eval v2 := by
    filter_upwards [hW.mem_nhds hy] with x hx
    simpa [Pi.add_apply] using hadd hx
  rw [(complexIndependentJet_eventuallyEq hnear word).self_of_nhds]
  exact complexIndependentJet_add hW h1 h2 word y hy

/-- Reading a smooth representative on a subset keeps that smoothness. -/
private theorem assignment_contDiffOn {d : ℕ} {g : LiftedFunction Tag d}
    (r : g.Representative) {W : Set (ComplexSpace d)} (hsub : W ⊆ g.domain r)
    {f : ComplexSpace d → ℂ} (hf : EqOn f (g.value r) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) f W :=
  ((g.smooth r).mono hsub).congr fun _ hx => hf hx

/-- Paired raw representatives split a transition that reads one logarithm.
Both sides use that logarithm. The second core's own logarithm is not read.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumRaw_transition_eval_add
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v v1 v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
      ComplexSpace (n + k) → ℂ)
    (rParent : SumRepresentative (C1.raw sign ⟨j.castSucc, α⟩)
      (C2.raw sign ⟨j.castSucc, α⟩))
    {W : Set (ComplexSpace (n + k))}
    (hParent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      ((sumLifted (C1.raw sign ⟨j.castSucc, α⟩) (C2.raw sign ⟨j.castSucc, α⟩)).value
        rParent) W)
    (hParent1 : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      ((C1.raw sign ⟨j.castSucc, α⟩).value rParent.left) W)
    (hParent2 : EqOn (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      ((C2.raw sign ⟨j.castSucc, α⟩).value rParent.right) W)
    (rChild : ∀ a, a ∈ terms → SumRepresentative
      (C1.raw sign (PacketLabel.child j α a))
      (C2.raw sign (PacketLabel.child j α a)))
    (hChild : ∀ a (ha : a ∈ terms), EqOn
      (v (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((sumLifted (C1.raw sign (PacketLabel.child j α a))
        (C2.raw sign (PacketLabel.child j α a))).value (rChild a ha)) W)
    (hChild1 : ∀ a (ha : a ∈ terms), EqOn
      (v1 (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((C1.raw sign (PacketLabel.child j α a)).value (rChild a ha).left) W)
    (hChild2 : ∀ a (ha : a ∈ terms), EqOn
      (v2 (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((C2.raw sign (PacketLabel.child j α a)).value (rChild a ha).right) W)
    (hlog1 : EqOn (v (PacketAtom.logarithm sign j j))
      (v1 (PacketAtom.logarithm sign j j)) W)
    (hlog2 : EqOn (v (PacketAtom.logarithm sign j j))
      (v2 (PacketAtom.logarithm sign j j)) W)
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    (PacketFormula.transition sign j α terms).eval v y =
      (PacketFormula.transition sign j α terms).eval v1 y +
        (PacketFormula.transition sign j α terms).eval v2 y := by
  have hparent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      (fun x => v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) x +
        v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) x) W := by
    intro x hx
    calc
      v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x
          = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
              (C2.raw sign ⟨j.castSucc, α⟩)).value rParent x := hParent hx
      _ = (C1.raw sign ⟨j.castSucc, α⟩).value rParent.left x +
            (C2.raw sign ⟨j.castSucc, α⟩).value rParent.right x := rfl
      _ = v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) x +
            v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) x :=
          congrArg₂ HAdd.hAdd (hParent1 hx).symm (hParent2 hx).symm
  have hchild : ∀ a ∈ terms, EqOn (v (PacketAtom.raw sign (PacketLabel.child j α a)))
      (fun x => v1 (PacketAtom.raw sign (PacketLabel.child j α a)) x +
        v2 (PacketAtom.raw sign (PacketLabel.child j α a)) x) W := by
    intro a ha x hx
    calc
      v (PacketAtom.raw sign (PacketLabel.child j α a)) x
          = (sumLifted (C1.raw sign (PacketLabel.child j α a))
              (C2.raw sign (PacketLabel.child j α a))).value (rChild a ha) x :=
            hChild a ha hx
      _ = (C1.raw sign (PacketLabel.child j α a)).value (rChild a ha).left x +
            (C2.raw sign (PacketLabel.child j α a)).value (rChild a ha).right x := rfl
      _ = v1 (PacketAtom.raw sign (PacketLabel.child j α a)) x +
            v2 (PacketAtom.raw sign (PacketLabel.child j α a)) x :=
          congrArg₂ HAdd.hAdd (hChild1 a ha hx).symm (hChild2 a ha hx).symm
  exact transition_eval_add sign j α terms v v1 v2 hlog1 hlog2 hparent hchild hy

/-- Those paired representatives are smooth on their domains, so every
independent jet of the transition splits on a neighborhood inside the domains.
Both sides use the sum's logarithm. Source: `04-calculus.tex:101–127,184–196,351–403`. -/
theorem sumRaw_transition_jet_add
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v v1 v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
      ComplexSpace (n + k) → ℂ)
    (rParent : SumRepresentative (C1.raw sign ⟨j.castSucc, α⟩)
      (C2.raw sign ⟨j.castSucc, α⟩))
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hParent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      ((sumLifted (C1.raw sign ⟨j.castSucc, α⟩) (C2.raw sign ⟨j.castSucc, α⟩)).value
        rParent) W)
    (hParent1 : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      ((C1.raw sign ⟨j.castSucc, α⟩).value rParent.left) W)
    (hParent2 : EqOn (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      ((C2.raw sign ⟨j.castSucc, α⟩).value rParent.right) W)
    (hParentDom1 : W ⊆ (C1.raw sign ⟨j.castSucc, α⟩).domain rParent.left)
    (hParentDom2 : W ⊆ (C2.raw sign ⟨j.castSucc, α⟩).domain rParent.right)
    (rChild : ∀ a, a ∈ terms → SumRepresentative
      (C1.raw sign (PacketLabel.child j α a))
      (C2.raw sign (PacketLabel.child j α a)))
    (hChild : ∀ a (ha : a ∈ terms), EqOn
      (v (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((sumLifted (C1.raw sign (PacketLabel.child j α a))
        (C2.raw sign (PacketLabel.child j α a))).value (rChild a ha)) W)
    (hChild1 : ∀ a (ha : a ∈ terms), EqOn
      (v1 (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((C1.raw sign (PacketLabel.child j α a)).value (rChild a ha).left) W)
    (hChild2 : ∀ a (ha : a ∈ terms), EqOn
      (v2 (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((C2.raw sign (PacketLabel.child j α a)).value (rChild a ha).right) W)
    (hChildDom1 : ∀ a (ha : a ∈ terms),
      W ⊆ (C1.raw sign (PacketLabel.child j α a)).domain (rChild a ha).left)
    (hChildDom2 : ∀ a (ha : a ∈ terms),
      W ⊆ (C2.raw sign (PacketLabel.child j α a)).domain (rChild a ha).right)
    (rLog : ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).Representative)
    (hLog : EqOn (v (PacketAtom.logarithm sign j j))
      (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W)
    (hLog1 : EqOn (v1 (PacketAtom.logarithm sign j j))
      (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W)
    (hLog2 : EqOn (v2 (PacketAtom.logarithm sign j j))
      (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W)
    (hLogDom : W ⊆ ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).domain rLog)
    (word : List (ComplexDerivativeSlot (n + k)))
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    complexIndependentJet word ((PacketFormula.transition sign j α terms).eval v) y =
      complexIndependentJet word ((PacketFormula.transition sign j α terms).eval v1) y +
        complexIndependentJet word
          ((PacketFormula.transition sign j α terms).eval v2) y := by
  have hlog1 : EqOn (v (PacketAtom.logarithm sign j j))
      (v1 (PacketAtom.logarithm sign j j)) W := by
    intro x hx
    rw [hLog hx, hLog1 hx]
  have hlog2 : EqOn (v (PacketAtom.logarithm sign j j))
      (v2 (PacketAtom.logarithm sign j j)) W := by
    intro x hx
    rw [hLog hx, hLog2 hx]
  have hparent1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
    assignment_contDiffOn rParent.left hParentDom1 hParent1
  have hparent2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
    assignment_contDiffOn rParent.right hParentDom2 hParent2
  have hlogS1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.logarithm sign j j)) W :=
    assignment_contDiffOn rLog hLogDom hLog1
  have hlogS2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.logarithm sign j j)) W :=
    assignment_contDiffOn rLog hLogDom hLog2
  have hchild1 : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (v1 (PacketAtom.raw sign (PacketLabel.child j α a))) W :=
    fun a ha => assignment_contDiffOn (rChild a ha).left (hChildDom1 a ha) (hChild1 a ha)
  have hchild2 : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (v2 (PacketAtom.raw sign (PacketLabel.child j α a))) W :=
    fun a ha => assignment_contDiffOn (rChild a ha).right (hChildDom2 a ha) (hChild2 a ha)
  have hsmooth1 := transition_eval_contDiffOn sign j α terms v1 hparent1 hlogS1 hchild1
  have hsmooth2 := transition_eval_contDiffOn sign j α terms v2 hparent2 hlogS2 hchild2
  have hadd : EqOn ((PacketFormula.transition sign j α terms).eval v)
      (fun x => (PacketFormula.transition sign j α terms).eval v1 x +
        (PacketFormula.transition sign j α terms).eval v2 x) W := by
    intro x hx
    exact sumRaw_transition_eval_add C1 C2 hfree hlift sign j α terms v v1 v2 rParent
      hParent hParent1 hParent2 rChild hChild hChild1 hChild2 hlog1 hlog2 hx
  exact transition_jet_add sign j α terms v v1 v2 hW hadd hsmooth1 hsmooth2 word hy

private theorem parent_ne_child {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) :
    PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩ ≠
      PacketAtom.raw (C := C) sign (PacketLabel.child j α a) := by
  intro h
  injection h with _ hlabel
  have hidx := congrArg (fun lab : PacketLabel m => (lab.fst : ℕ)) hlabel
  simp only [PacketLabel.child, Fin.val_castSucc, Fin.val_mk] at hidx
  omega

private theorem raw_child_exponent_eq {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) {b c : ℝ}
    (h : PacketAtom.raw (C := C) sign (PacketLabel.child j α b) =
      PacketAtom.raw (C := C) sign (PacketLabel.child j α c)) : b = c := by
  injection h with _ hlabel
  let proj (lab : PacketLabel m) : ℝ :=
    if hidx : lab.fst.val = j.val + 1 then
      (cast (congrArg Space hidx) lab.snd) (Fin.last j.val)
    else 0
  have hproj : proj (PacketLabel.child j α b) = proj (PacketLabel.child j α c) :=
    congrArg proj hlabel
  have hb : proj (PacketLabel.child j α b) = b := by
    simp only [proj, PacketLabel.child, Fin.val_mk, dite_eq_left rfl, cast_eq, Fin.snoc_last]
  have hc : proj (PacketLabel.child j α c) = c := by
    simp only [proj, PacketLabel.child, Fin.val_mk, dite_eq_left rfl, cast_eq, Fin.snoc_last]
  exact hb.symm.trans (hproj.trans hc)

/-- The first list entry whose raw atom is `atom` supplies the value. -/
private noncomputable def readMatchedChild {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (valueAt : ℝ → ℂ) (atom : PacketAtom C) : List ℝ → ℂ
  | [] => 0
  | b :: bs =>
    @dite ℂ (atom = PacketAtom.raw (C := C) sign (PacketLabel.child j α b))
      (Classical.propDecidable _) (fun _ => valueAt b)
      (fun _ => readMatchedChild sign j α valueAt atom bs)

private theorem readMatchedChild_eq {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (valueAt : ℝ → ℂ)
    (c : ℝ) (xs : List ℝ) (hc : c ∈ xs) :
    readMatchedChild (C := C) sign j α valueAt
      (PacketAtom.raw (C := C) sign (PacketLabel.child j α c)) xs = valueAt c := by
  induction xs with
  | nil => cases hc
  | cons b bs ih =>
    rw [readMatchedChild]
    by_cases h : PacketAtom.raw (C := C) sign (PacketLabel.child j α c) =
        PacketAtom.raw (C := C) sign (PacketLabel.child j α b)
    · rw [dite_eq_left h]
      have hcEq : c = b := raw_child_exponent_eq sign j α h
      subst hcEq
      rfl
    · rw [dite_eq_right h]
      have hcbs : c ∈ bs := by
        rcases List.mem_cons.mp hc with hc | hc
        · exact (h (by subst hc; rfl)).elim
        · exact hc
      exact ih hcbs

/-- At one path point, the sum's transition jet splits into the two sides of
its paired raw representatives. An empty child list has no logarithm atom.
A nonempty list uses the sum's logarithm on both sides.
Source: `04-calculus.tex:101–127,184–196,351–403`. -/
theorem sumFormulaTransition_jet_add
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {D : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms) D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    ∃ v1 v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ,
      Φ.jet word z =
        complexIndependentJet word
          ((PacketFormula.transition sign j α terms).eval v1) (T.input z) +
        complexIndependentJet word
          ((PacketFormula.transition sign j α terms).eval v2) (T.input z) := by
  classical
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  have hPmem : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift) sign j α terms).atoms := by
    refine (mem_transition_atoms sign j α terms _).2 (Or.inl rfl)
  obtain ⟨rP, _htagP, hWP, heqP⟩ := hreps _ hPmem
  have hParentL : W ⊆ (C1.raw sign ⟨j.castSucc, α⟩).domain rP.left :=
    fun _ hy => (hWP hy).1
  have hParentR : W ⊆ (C2.raw sign ⟨j.castSucc, α⟩).domain rP.right :=
    fun _ hy => (hWP hy).2
  cases terms with
  | nil =>
    let v1 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y else 0
    let v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y else 0
    have hne : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ≠
        PacketAtom.raw sign ⟨j.castSucc, α⟩ := by
      intro h
      cases h
    have hparent1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
      assignment_contDiffOn rP.left hParentL (by
        intro _ _
        simp [v1, ite_eq_left rfl])
    have hparent2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
      assignment_contDiffOn rP.right hParentR (by
        intro _ _
        simp [v2, ite_eq_left rfl])
    have hlog1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.logarithm sign j j)) W :=
      (contDiffOn_const (c := (0 : ℂ))).congr (by
        intro y _
        simp [v1, ite_eq_right hne])
    have hlog2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.logarithm sign j j)) W :=
      (contDiffOn_const (c := (0 : ℂ))).congr (by
        intro y _
        simp [v2, ite_eq_right hne])
    have hchild1 : ∀ a ∈ ([] : List ℝ), ContDiffOn ℝ (⊤ : ℕ∞)
        (v1 (PacketAtom.raw sign (PacketLabel.child j α a))) W := by
      intro _ ha
      cases ha
    have hchild2 : ∀ a ∈ ([] : List ℝ), ContDiffOn ℝ (⊤ : ℕ∞)
        (v2 (PacketAtom.raw sign (PacketLabel.child j α a))) W := by
      intro _ ha
      cases ha
    have hsmooth1 := transition_eval_contDiffOn sign j α [] v1 hparent1 hlog1 hchild1
    have hsmooth2 := transition_eval_contDiffOn sign j α [] v2 hparent2 hlog2 hchild2
    have hadd : EqOn ((PacketFormula.transition sign j α []).eval v)
        (fun y => (PacketFormula.transition sign j α []).eval v1 y +
          (PacketFormula.transition sign j α []).eval v2 y) W := by
      intro y hy
      change (PacketFormula.transition sign j α []).eval v y =
        (PacketFormula.transition sign j α []).eval v1 y +
          (PacketFormula.transition sign j α []).eval v2 y
      rw [transition_eval, transition_eval, transition_eval]
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
      have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
        simp [v1, ite_eq_left rfl]
      have hv2 : v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := by
        simp [v2, ite_eq_left rfl]
      calc
        v (PacketAtom.raw sign ⟨j.castSucc, α⟩) y
            = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
                (C2.raw sign ⟨j.castSucc, α⟩)).value rP y := heqP hy
        _ = (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y +
              (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := rfl
        _ = v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y +
              v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y := by rw [hv1, hv2]
    refine ⟨v1, v2, ?_⟩
    rw [hjet word]
    exact transition_jet_add sign j α [] v v1 v2 hW hadd hsmooth1 hsmooth2 word hWz
  | cons a0 rest =>
    have hLmem : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ∈
        (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift)
          sign j α (a0 :: rest)).atoms := by
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨a0, List.mem_cons_self (a := a0) (l := rest), Or.inl rfl⟩)
    obtain ⟨rLog, _htagL, hWL, heqL⟩ := hreps _ hLmem
    have hCmem : ∀ b, b ∈ a0 :: rest →
        PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
            (PacketLabel.child j α b) ∈
          (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift)
            sign j α (a0 :: rest)).atoms := by
      intro b hb
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨b, hb, Or.inr rfl⟩)
    let hrep (b : ℝ) (hb : b ∈ a0 :: rest) :=
      hreps (PacketAtom.raw sign (PacketLabel.child j α b)) (hCmem b hb)
    let rC (b : ℝ) (hb : b ∈ a0 :: rest) : SumRepresentative
        (C1.raw sign (PacketLabel.child j α b))
        (C2.raw sign (PacketLabel.child j α b)) :=
      Classical.choose (hrep b hb)
    let leftAt : ℝ → ComplexSpace (n + k) → ℂ := fun b y =>
      @dite ℂ (b ∈ a0 :: rest) (Classical.propDecidable _)
        (fun hb => (C1.raw sign (PacketLabel.child j α b)).value (rC b hb).left y)
        (fun _ => 0)
    let rightAt : ℝ → ComplexSpace (n + k) → ℂ := fun b y =>
      @dite ℂ (b ∈ a0 :: rest) (Classical.propDecidable _)
        (fun hb => (C2.raw sign (PacketLabel.child j α b)).value (rC b hb).right y)
        (fun _ => 0)
    let v1 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y
      else if atom = PacketAtom.logarithm sign j j then
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
      else
        readMatchedChild sign j α (fun b => leftAt b y) atom (a0 :: rest)
    let v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y
      else if atom = PacketAtom.logarithm sign j j then
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
      else
        readMatchedChild sign j α (fun b => rightAt b y) atom (a0 :: rest)
    have hlogNe : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ≠
        PacketAtom.raw sign ⟨j.castSucc, α⟩ := by
      intro h
      cases h
    have hParent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
          (C2.raw sign ⟨j.castSucc, α⟩)).value rP) W := heqP
    have hParent1 : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((C1.raw sign ⟨j.castSucc, α⟩).value rP.left) W := by
      intro _ _
      simp [v1, ite_eq_left rfl]
    have hParent2 : EqOn (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((C2.raw sign ⟨j.castSucc, α⟩).value rP.right) W := by
      intro _ _
      simp [v2, ite_eq_left rfl]
    have hLog : EqOn (v (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := heqL
    have hLog1 : EqOn (v1 (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := by
      intro _ _
      simp [v1, ite_eq_right hlogNe]
    have hLog2 : EqOn (v2 (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := by
      intro _ _
      simp [v2, ite_eq_right hlogNe]
    have hChild : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((sumLifted (C1.raw sign (PacketLabel.child j α b))
          (C2.raw sign (PacketLabel.child j α b))).value (rC b hb)) W :=
      fun b hb => (Classical.choose_spec (hrep b hb)).2.2
    have hChild1 : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v1 (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((C1.raw sign (PacketLabel.child j α b)).value (rC b hb).left) W := by
      intro b hb y _
      have hneP := (parent_ne_child (C := sumPacketCore C1 C2 hfree hlift)
        sign j α b).symm
      have hneL : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
          (PacketLabel.child j α b) ≠
          PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j := by
        intro h
        cases h
      simp only [v1, ite_eq_right hneP, ite_eq_right hneL]
      rw [readMatchedChild_eq sign j α (fun c => leftAt c y) b (a0 :: rest) hb]
      simp only [leftAt]
      rw [dite_eq_left (h := Classical.propDecidable _) hb]
    have hChild2 : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v2 (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((C2.raw sign (PacketLabel.child j α b)).value (rC b hb).right) W := by
      intro b hb y _
      have hneP := (parent_ne_child (C := sumPacketCore C1 C2 hfree hlift)
        sign j α b).symm
      have hneL : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
          (PacketLabel.child j α b) ≠
          PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j := by
        intro h
        cases h
      simp only [v2, ite_eq_right hneP, ite_eq_right hneL]
      rw [readMatchedChild_eq sign j α (fun c => rightAt c y) b (a0 :: rest) hb]
      simp only [rightAt]
      rw [dite_eq_left (h := Classical.propDecidable _) hb]
    have hChildDom1 : ∀ b (hb : b ∈ a0 :: rest),
        W ⊆ (C1.raw sign (PacketLabel.child j α b)).domain (rC b hb).left :=
      fun b hb _ hy => ((Classical.choose_spec (hrep b hb)).2.1 hy).1
    have hChildDom2 : ∀ b (hb : b ∈ a0 :: rest),
        W ⊆ (C2.raw sign (PacketLabel.child j α b)).domain (rC b hb).right :=
      fun b hb _ hy => ((Classical.choose_spec (hrep b hb)).2.1 hy).2
    refine ⟨v1, v2, ?_⟩
    rw [hjet word]
    exact sumRaw_transition_jet_add C1 C2 hfree hlift sign j α (a0 :: rest) v v1 v2 rP
      hW hParent hParent1 hParent2 hParentL hParentR rC hChild hChild1 hChild2
      hChildDom1 hChildDom2 rLog hLog hLog1 hLog2 hWL word hWz

/-- Assignments that agree on the parent, the logarithm, and every retained
child have the same transition jets on that open set.
Source: `04-calculus.tex:101–127`. -/
theorem transition_jet_of_agree
    {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v v1 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hparent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W)
    (hlog : EqOn (v (PacketAtom.logarithm sign j j))
      (v1 (PacketAtom.logarithm sign j j)) W)
    (hchild : ∀ a ∈ terms, EqOn
      (v (PacketAtom.raw sign (PacketLabel.child j α a)))
      (v1 (PacketAtom.raw sign (PacketLabel.child j α a))) W)
    (word : List (ComplexDerivativeSlot (n + k)))
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    complexIndependentJet word
        ((PacketFormula.transition sign j α terms).eval v) y =
      complexIndependentJet word
        ((PacketFormula.transition sign j α terms).eval v1) y := by
  have hfun : EqOn ((PacketFormula.transition sign j α terms).eval v)
      ((PacketFormula.transition sign j α terms).eval v1) W := by
    intro x hx
    rw [transition_eval, transition_eval, hparent hx]
    refine congrArg (fun t =>
      v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) x + t) ?_
    refine congrArg (fun t => (-1 : ℂ) * t) ?_
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro a ha
    rw [hlog hx, hchild a ha hx]
  have hnear : (PacketFormula.transition sign j α terms).eval v =ᶠ[𝓝 y]
      (PacketFormula.transition sign j α terms).eval v1 := by
    filter_upwards [hW.mem_nhds hy] with x hx
    exact hfun hx
  exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds

/-- The same parent, logarithm, and child values give the same transition
jets when the two assignments live on different cores. The expanded formula
reads only those values. Source: `04-calculus.tex:101–127`. -/
private theorem transition_jet_crossCore
    {C C' : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (v' : PacketAtom C' → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hparent : EqOn (v (PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩))
      (v' (PacketAtom.raw (C := C') sign ⟨j.castSucc, α⟩)) W)
    (hlog : EqOn (v (PacketAtom.logarithm (C := C) sign j j))
      (v' (PacketAtom.logarithm (C := C') sign j j)) W)
    (hchild : ∀ a ∈ terms, EqOn
      (v (PacketAtom.raw (C := C) sign (PacketLabel.child j α a)))
      (v' (PacketAtom.raw (C := C') sign (PacketLabel.child j α a))) W)
    (word : List (ComplexDerivativeSlot (n + k)))
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    complexIndependentJet word
        ((PacketFormula.transition (C := C) sign j α terms).eval v) y =
      complexIndependentJet word
        ((PacketFormula.transition (C := C') sign j α terms).eval v') y := by
  have hfun : EqOn ((PacketFormula.transition (C := C) sign j α terms).eval v)
      ((PacketFormula.transition (C := C') sign j α terms).eval v') W := by
    intro x hx
    rw [transition_eval (v := v), transition_eval (v := v'), hparent hx]
    refine congrArg (fun t =>
      v' (PacketAtom.raw (C := C') sign ⟨j.castSucc, α⟩) x + t) ?_
    refine congrArg (fun t => (-1 : ℂ) * t) ?_
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro a ha
    rw [hlog hx, hchild a ha hx]
  have hnear : (PacketFormula.transition (C := C) sign j α terms).eval v =ᶠ[𝓝 y]
      (PacketFormula.transition (C := C') sign j α terms).eval v' := by
    filter_upwards [hW.mem_nhds hy] with x hx
    exact hfun hx
  exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds

/-- The left side of the sum's transition jet equals the first core's jet
when the parent and every retained child use the same lifts. Those lifts
force the logarithm lifts to agree, because each logarithm lift is the
parent's band lift. The right side still reads the sum's logarithm.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumFormulaTransition_jet_eq_left
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms) D1)
    (hparentLift : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E1.raw sign ⟨j.castSucc, α⟩).lift)
    (hchildLift : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E1.raw sign (PacketLabel.child j α a)).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D)
    (hz1 : z ∈ D1) :
    ∃ v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ,
      Φ.jet word z = Φ1.jet word z +
        complexIndependentJet word
          ((PacketFormula.transition sign j α terms).eval v2) (T.input z) := by
  classical
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  obtain ⟨W1, vC, hW1, hWz1, hreps1, _, hjet1⟩ := Φ1.local_formula z hz1
  let U : Set (ComplexSpace (n + k)) := W ∩ W1
  have hU : IsOpen U := hW.inter hW1
  have hUz : T.input z ∈ U := ⟨hWz, hWz1⟩
  have hlogLift : (E.logarithm sign j j).lift = (E1.logarithm sign j j).lift := by
    rw [E.logarithm_lift sign j j, E1.logarithm_lift sign j j,
      ← E.raw_lift sign j α, ← E1.raw_lift sign j α, hparentLift]
  have hPmem : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift) sign j α terms).atoms := by
    refine (mem_transition_atoms sign j α terms _).2 (Or.inl rfl)
  have hPmem1 : PacketAtom.raw (C := C1) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C1) sign j α terms).atoms := by
    refine (mem_transition_atoms sign j α terms _).2 (Or.inl rfl)
  obtain ⟨rP, htagP, hWP, heqP⟩ := hreps _ hPmem
  obtain ⟨rP1, htagP1, hWP1, heqP1⟩ := hreps1 _ hPmem1
  have hParentL : W ⊆ (C1.raw sign ⟨j.castSucc, α⟩).domain rP.left :=
    fun _ hy => (hWP hy).1
  have hParentR : W ⊆ (C2.raw sign ⟨j.castSucc, α⟩).domain rP.right :=
    fun _ hy => (hWP hy).2
  have hparentTag : (C1.raw sign ⟨j.castSucc, α⟩).tag rP.left =
      (C1.raw sign ⟨j.castSucc, α⟩).tag rP1 := by
    calc
      (C1.raw sign ⟨j.castSucc, α⟩).tag rP.left
          = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
              (C2.raw sign ⟨j.castSucc, α⟩)).tag rP := rfl
      _ = (E.raw sign ⟨j.castSucc, α⟩).lift := htagP
      _ = (E1.raw sign ⟨j.castSucc, α⟩).lift := hparentLift
      _ = (C1.raw sign ⟨j.castSucc, α⟩).tag rP1 := htagP1.symm
  have hparentSide : EqOn ((C1.raw sign ⟨j.castSucc, α⟩).value rP.left)
      (vC (PacketAtom.raw (C := C1) sign ⟨j.castSucc, α⟩)) U := by
    intro y hy
    have hov := (C1.raw sign ⟨j.castSucc, α⟩).overlap rP.left rP1 hparentTag
      ⟨hParentL hy.1, hWP1 hy.2⟩
    exact hov.trans (heqP1 hy.2).symm
  cases terms with
  | nil =>
    let v1 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y else 0
    let v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y else 0
    have hne : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ≠
        PacketAtom.raw sign ⟨j.castSucc, α⟩ := by
      intro h
      cases h
    have hparent1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
      assignment_contDiffOn rP.left hParentL (by
        intro _ _
        simp [v1, ite_eq_left rfl])
    have hparent2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
      assignment_contDiffOn rP.right hParentR (by
        intro _ _
        simp [v2, ite_eq_left rfl])
    have hlog1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.logarithm sign j j)) W :=
      (contDiffOn_const (c := (0 : ℂ))).congr (by
        intro y _
        simp [v1, ite_eq_right hne])
    have hlog2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.logarithm sign j j)) W :=
      (contDiffOn_const (c := (0 : ℂ))).congr (by
        intro y _
        simp [v2, ite_eq_right hne])
    have hchild1 : ∀ a ∈ ([] : List ℝ), ContDiffOn ℝ (⊤ : ℕ∞)
        (v1 (PacketAtom.raw sign (PacketLabel.child j α a))) W := by
      intro _ ha
      cases ha
    have hchild2 : ∀ a ∈ ([] : List ℝ), ContDiffOn ℝ (⊤ : ℕ∞)
        (v2 (PacketAtom.raw sign (PacketLabel.child j α a))) W := by
      intro _ ha
      cases ha
    have hsmooth1 := transition_eval_contDiffOn sign j α [] v1 hparent1 hlog1 hchild1
    have hsmooth2 := transition_eval_contDiffOn sign j α [] v2 hparent2 hlog2 hchild2
    have hadd : EqOn ((PacketFormula.transition sign j α []).eval v)
        (fun y => (PacketFormula.transition sign j α []).eval v1 y +
          (PacketFormula.transition sign j α []).eval v2 y) W := by
      intro y hy
      change (PacketFormula.transition sign j α []).eval v y =
        (PacketFormula.transition sign j α []).eval v1 y +
          (PacketFormula.transition sign j α []).eval v2 y
      rw [transition_eval, transition_eval, transition_eval]
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
      have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
        simp [v1, ite_eq_left rfl]
      have hv2 : v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := by
        simp [v2, ite_eq_left rfl]
      calc
        v (PacketAtom.raw sign ⟨j.castSucc, α⟩) y
            = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
                (C2.raw sign ⟨j.castSucc, α⟩)).value rP y := heqP hy
        _ = (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y +
              (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := rfl
        _ = v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y +
              v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y := by rw [hv1, hv2]
    refine ⟨v2, ?_⟩
    rw [hjet word]
    have hsplit := transition_jet_add sign j α [] v v1 v2 hW hadd hsmooth1 hsmooth2
      word hWz
    have hleft : complexIndependentJet word
        ((PacketFormula.transition sign j α []).eval v1) (T.input z) =
        Φ1.jet word z := by
      rw [hjet1 word]
      have hfun : EqOn ((PacketFormula.transition sign j α []).eval v1)
          ((PacketFormula.transition sign j α []).eval vC) U := by
        intro y hy
        rw [transition_eval, transition_eval]
        simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
        have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
            (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
          simp [v1, ite_eq_left rfl]
        exact hv1.trans (hparentSide hy)
      have hnear : (PacketFormula.transition sign j α []).eval v1 =ᶠ[𝓝 (T.input z)]
          (PacketFormula.transition sign j α []).eval vC := by
        filter_upwards [hU.mem_nhds hUz] with y hy
        exact hfun hy
      exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds
    rw [hsplit, hleft]
  | cons a0 rest =>
    have hLmem : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ∈
        (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift)
          sign j α (a0 :: rest)).atoms := by
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨a0, List.mem_cons_self (a := a0) (l := rest), Or.inl rfl⟩)
    obtain ⟨rLog, htagL, hWL, heqL⟩ := hreps _ hLmem
    have hLmem1 : PacketAtom.logarithm (C := C1) sign j j ∈
        (PacketFormula.transition (C := C1) sign j α (a0 :: rest)).atoms := by
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨a0, List.mem_cons_self (a := a0) (l := rest), Or.inl rfl⟩)
    obtain ⟨rLog1, htagL1, hWL1, heqL1⟩ := hreps1 _ hLmem1
    have hlogTag : (C1.logarithm sign j j).tag rLog =
        (C1.logarithm sign j j).tag rLog1 := by
      calc
        (C1.logarithm sign j j).tag rLog
            = ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).tag rLog := rfl
        _ = (E.logarithm sign j j).lift := htagL
        _ = (E1.logarithm sign j j).lift := hlogLift
        _ = (C1.logarithm sign j j).tag rLog1 := htagL1.symm
    have hlogSide : EqOn
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog)
        (vC (PacketAtom.logarithm (C := C1) sign j j)) U := by
      intro y hy
      have hov := (C1.logarithm sign j j).overlap rLog rLog1 hlogTag
        ⟨hWL hy.1, hWL1 hy.2⟩
      exact hov.trans (heqL1 hy.2).symm
    have hCmem : ∀ b, b ∈ a0 :: rest →
        PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
            (PacketLabel.child j α b) ∈
          (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift)
            sign j α (a0 :: rest)).atoms := by
      intro b hb
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨b, hb, Or.inr rfl⟩)
    let hrep (b : ℝ) (hb : b ∈ a0 :: rest) :=
      hreps (PacketAtom.raw sign (PacketLabel.child j α b)) (hCmem b hb)
    let rC (b : ℝ) (hb : b ∈ a0 :: rest) : SumRepresentative
        (C1.raw sign (PacketLabel.child j α b))
        (C2.raw sign (PacketLabel.child j α b)) :=
      Classical.choose (hrep b hb)
    let leftAt : ℝ → ComplexSpace (n + k) → ℂ := fun b y =>
      @dite ℂ (b ∈ a0 :: rest) (Classical.propDecidable _)
        (fun hb => (C1.raw sign (PacketLabel.child j α b)).value (rC b hb).left y)
        (fun _ => 0)
    let rightAt : ℝ → ComplexSpace (n + k) → ℂ := fun b y =>
      @dite ℂ (b ∈ a0 :: rest) (Classical.propDecidable _)
        (fun hb => (C2.raw sign (PacketLabel.child j α b)).value (rC b hb).right y)
        (fun _ => 0)
    let v1 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y
      else if atom = PacketAtom.logarithm sign j j then
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
      else
        readMatchedChild sign j α (fun b => leftAt b y) atom (a0 :: rest)
    let v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y
      else if atom = PacketAtom.logarithm sign j j then
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
      else
        readMatchedChild sign j α (fun b => rightAt b y) atom (a0 :: rest)
    have hlogNe : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ≠
        PacketAtom.raw sign ⟨j.castSucc, α⟩ := by
      intro h
      cases h
    have hParent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
          (C2.raw sign ⟨j.castSucc, α⟩)).value rP) W := heqP
    have hParent1 : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((C1.raw sign ⟨j.castSucc, α⟩).value rP.left) W := by
      intro _ _
      simp [v1, ite_eq_left rfl]
    have hParent2 : EqOn (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((C2.raw sign ⟨j.castSucc, α⟩).value rP.right) W := by
      intro _ _
      simp [v2, ite_eq_left rfl]
    have hLog : EqOn (v (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := heqL
    have hLog1 : EqOn (v1 (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := by
      intro _ _
      simp [v1, ite_eq_right hlogNe]
    have hLog2 : EqOn (v2 (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := by
      intro _ _
      simp [v2, ite_eq_right hlogNe]
    have hChild : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((sumLifted (C1.raw sign (PacketLabel.child j α b))
          (C2.raw sign (PacketLabel.child j α b))).value (rC b hb)) W :=
      fun b hb => (Classical.choose_spec (hrep b hb)).2.2
    have hChild1 : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v1 (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((C1.raw sign (PacketLabel.child j α b)).value (rC b hb).left) W := by
      intro b hb y _
      have hneP := (parent_ne_child (C := sumPacketCore C1 C2 hfree hlift)
        sign j α b).symm
      have hneL : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
          (PacketLabel.child j α b) ≠
          PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j := by
        intro h
        cases h
      simp only [v1, ite_eq_right hneP, ite_eq_right hneL]
      rw [readMatchedChild_eq sign j α (fun c => leftAt c y) b (a0 :: rest) hb]
      simp only [leftAt]
      rw [dite_eq_left (h := Classical.propDecidable _) hb]
    have hChild2 : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v2 (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((C2.raw sign (PacketLabel.child j α b)).value (rC b hb).right) W := by
      intro b hb y _
      have hneP := (parent_ne_child (C := sumPacketCore C1 C2 hfree hlift)
        sign j α b).symm
      have hneL : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
          (PacketLabel.child j α b) ≠
          PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j := by
        intro h
        cases h
      simp only [v2, ite_eq_right hneP, ite_eq_right hneL]
      rw [readMatchedChild_eq sign j α (fun c => rightAt c y) b (a0 :: rest) hb]
      simp only [rightAt]
      rw [dite_eq_left (h := Classical.propDecidable _) hb]
    have hChildDom1 : ∀ b (hb : b ∈ a0 :: rest),
        W ⊆ (C1.raw sign (PacketLabel.child j α b)).domain (rC b hb).left :=
      fun b hb _ hy => ((Classical.choose_spec (hrep b hb)).2.1 hy).1
    have hChildDom2 : ∀ b (hb : b ∈ a0 :: rest),
        W ⊆ (C2.raw sign (PacketLabel.child j α b)).domain (rC b hb).right :=
      fun b hb _ hy => ((Classical.choose_spec (hrep b hb)).2.1 hy).2
    have hparentEq : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (vC (PacketAtom.raw (C := C1) sign ⟨j.castSucc, α⟩)) U := by
      intro y hy
      have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
        simp [v1, ite_eq_left rfl]
      exact hv1.trans (hparentSide hy)
    have hlogEq : EqOn (v1 (PacketAtom.logarithm sign j j))
        (vC (PacketAtom.logarithm (C := C1) sign j j)) U := by
      intro y hy
      have hv1 : v1 (PacketAtom.logarithm sign j j) y =
          ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y := by
        simp [v1, ite_eq_right hlogNe]
      exact hv1.trans (hlogSide hy)
    have hchildEq : ∀ a ∈ a0 :: rest, EqOn
        (v1 (PacketAtom.raw sign (PacketLabel.child j α a)))
        (vC (PacketAtom.raw (C := C1) sign (PacketLabel.child j α a))) U := by
      intro a ha y hy
      have hCmem1 : PacketAtom.raw (C := C1) sign (PacketLabel.child j α a) ∈
          (PacketFormula.transition (C := C1) sign j α (a0 :: rest)).atoms := by
        refine (mem_transition_atoms sign j α (a0 :: rest) _).2
          (Or.inr ⟨a, ha, Or.inr rfl⟩)
      obtain ⟨rA, htagA, hWA, heqA⟩ := hreps1 _ hCmem1
      have htag : (C1.raw sign (PacketLabel.child j α a)).tag (rC a ha).left =
          (C1.raw sign (PacketLabel.child j α a)).tag rA := by
        calc
          (C1.raw sign (PacketLabel.child j α a)).tag (rC a ha).left
              = (sumLifted (C1.raw sign (PacketLabel.child j α a))
                  (C2.raw sign (PacketLabel.child j α a))).tag (rC a ha) := rfl
          _ = (E.raw sign (PacketLabel.child j α a)).lift :=
              (Classical.choose_spec (hrep a ha)).1
          _ = (E1.raw sign (PacketLabel.child j α a)).lift := hchildLift a ha
          _ = (C1.raw sign (PacketLabel.child j α a)).tag rA := htagA.symm
      have hov := (C1.raw sign (PacketLabel.child j α a)).overlap
          (rC a ha).left rA htag
          ⟨((Classical.choose_spec (hrep a ha)).2.1 hy.1).1, hWA hy.2⟩
      exact ((hChild1 a ha hy.1).trans hov).trans (heqA hy.2).symm
    refine ⟨v2, ?_⟩
    rw [hjet word]
    have hsplit := sumRaw_transition_jet_add C1 C2 hfree hlift sign j α (a0 :: rest)
      v v1 v2 rP hW hParent hParent1 hParent2 hParentL hParentR rC hChild hChild1
      hChild2 hChildDom1 hChildDom2 rLog hLog hLog1 hLog2 hWL word hWz
    have hleft : complexIndependentJet word
        ((PacketFormula.transition sign j α (a0 :: rest)).eval v1) (T.input z) =
        Φ1.jet word z := by
      rw [hjet1 word]
      exact transition_jet_crossCore sign j α (a0 :: rest) v1 vC hU hparentEq hlogEq
        hchildEq word hUz
    rw [hsplit, hleft]

/-- The norm of the sum's transition jet is at most the first core's jet
plus the right side. The right side still reads the sum's logarithm.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumFormulaTransition_jet_norm_left
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms) D1)
    (hparentLift : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E1.raw sign ⟨j.castSucc, α⟩).lift)
    (hchildLift : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E1.raw sign (PacketLabel.child j α a)).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D)
    (hz1 : z ∈ D1) :
    ∃ v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ,
      ‖Φ.jet word z‖ ≤ ‖Φ1.jet word z‖ +
        ‖complexIndependentJet word
          ((PacketFormula.transition sign j α terms).eval v2) (T.input z)‖ := by
  obtain ⟨v2, hsplit⟩ := sumFormulaTransition_jet_eq_left C1 C2 hfree hlift E E1
    sign j α terms Φ Φ1 hparentLift hchildLift word hz hz1
  refine ⟨v2, ?_⟩
  rw [hsplit]
  exact norm_add_le _ _

private theorem lifted_tag_of_eq {g g' : LiftedFunction Tag (n + k)}
    (h : g = g') (r : g.Representative) :
    g'.tag (cast (congrArg LiftedFunction.Representative h) r) = g.tag r := by
  induction h
  rfl

private theorem lifted_value_of_eq {g g' : LiftedFunction Tag (n + k)}
    (h : g = g') (r : g.Representative) (y : ComplexSpace (n + k)) :
    g'.value (cast (congrArg LiftedFunction.Representative h) r) y = g.value r y := by
  induction h
  rfl

private theorem lifted_domain_of_eq {g g' : LiftedFunction Tag (n + k)}
    (h : g = g') (r : g.Representative) :
    g'.domain (cast (congrArg LiftedFunction.Representative h) r) = g.domain r := by
  induction h
  rfl

/-- At one path point the sum's transition jet is the sum of the two input
jets. Each side uses that input's lifts on the parent and the retained
children. A nonempty list also needs the second logarithm to be the first,
since both sides of the sum read the first logarithm.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumFormulaTransition_jet_eq_cores
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {D D1 D2 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms) D1)
    (Φ2 : FormulaEvaluation E2 (PacketFormula.transition sign j α terms) D2)
    (hparentLift1 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E1.raw sign ⟨j.castSucc, α⟩).lift)
    (hparentLift2 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E2.raw sign ⟨j.castSucc, α⟩).lift)
    (hchildLift1 : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E1.raw sign (PacketLabel.child j α a)).lift)
    (hchildLift2 : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E2.raw sign (PacketLabel.child j α a)).lift)
    (hlogFun : terms ≠ [] → C2.logarithm sign j j = C1.logarithm sign j j)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D)
    (hz1 : z ∈ D1) (hz2 : z ∈ D2) :
    Φ.jet word z = Φ1.jet word z + Φ2.jet word z := by
  classical
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  obtain ⟨W1, vC1, hW1, hWz1, hreps1, _, hjet1⟩ := Φ1.local_formula z hz1
  obtain ⟨W2, vC2, hW2, hWz2, hreps2, _, hjet2⟩ := Φ2.local_formula z hz2
  let U1 : Set (ComplexSpace (n + k)) := W ∩ W1
  let U2 : Set (ComplexSpace (n + k)) := W ∩ W2
  have hU1 : IsOpen U1 := hW.inter hW1
  have hU2 : IsOpen U2 := hW.inter hW2
  have hUz1 : T.input z ∈ U1 := ⟨hWz, hWz1⟩
  have hUz2 : T.input z ∈ U2 := ⟨hWz, hWz2⟩
  have hlogLift1 : (E.logarithm sign j j).lift = (E1.logarithm sign j j).lift := by
    rw [E.logarithm_lift sign j j, E1.logarithm_lift sign j j,
      ← E.raw_lift sign j α, ← E1.raw_lift sign j α, hparentLift1]
  have hlogLift2 : (E.logarithm sign j j).lift = (E2.logarithm sign j j).lift := by
    rw [E.logarithm_lift sign j j, E2.logarithm_lift sign j j,
      ← E.raw_lift sign j α, ← E2.raw_lift sign j α, hparentLift2]
  have hPmem : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift) sign j α terms).atoms := by
    refine (mem_transition_atoms sign j α terms _).2 (Or.inl rfl)
  have hPmem1 : PacketAtom.raw (C := C1) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C1) sign j α terms).atoms := by
    refine (mem_transition_atoms sign j α terms _).2 (Or.inl rfl)
  have hPmem2 : PacketAtom.raw (C := C2) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C2) sign j α terms).atoms := by
    refine (mem_transition_atoms sign j α terms _).2 (Or.inl rfl)
  obtain ⟨rP, htagP, hWP, heqP⟩ := hreps _ hPmem
  obtain ⟨rP1, htagP1, hWP1, heqP1⟩ := hreps1 _ hPmem1
  obtain ⟨rP2, htagP2, hWP2, heqP2⟩ := hreps2 _ hPmem2
  have hParentL : W ⊆ (C1.raw sign ⟨j.castSucc, α⟩).domain rP.left :=
    fun _ hy => (hWP hy).1
  have hParentR : W ⊆ (C2.raw sign ⟨j.castSucc, α⟩).domain rP.right :=
    fun _ hy => (hWP hy).2
  have hparentTag1 : (C1.raw sign ⟨j.castSucc, α⟩).tag rP.left =
      (C1.raw sign ⟨j.castSucc, α⟩).tag rP1 := by
    calc
      (C1.raw sign ⟨j.castSucc, α⟩).tag rP.left
          = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
              (C2.raw sign ⟨j.castSucc, α⟩)).tag rP := rfl
      _ = (E.raw sign ⟨j.castSucc, α⟩).lift := htagP
      _ = (E1.raw sign ⟨j.castSucc, α⟩).lift := hparentLift1
      _ = (C1.raw sign ⟨j.castSucc, α⟩).tag rP1 := htagP1.symm
  have hparentTag2 : (C2.raw sign ⟨j.castSucc, α⟩).tag rP.right =
      (C2.raw sign ⟨j.castSucc, α⟩).tag rP2 := by
    calc
      (C2.raw sign ⟨j.castSucc, α⟩).tag rP.right
          = (C1.raw sign ⟨j.castSucc, α⟩).tag rP.left := rP.tag_eq.symm
      _ = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
            (C2.raw sign ⟨j.castSucc, α⟩)).tag rP := rfl
      _ = (E.raw sign ⟨j.castSucc, α⟩).lift := htagP
      _ = (E2.raw sign ⟨j.castSucc, α⟩).lift := hparentLift2
      _ = (C2.raw sign ⟨j.castSucc, α⟩).tag rP2 := htagP2.symm
  have hparentSide1 : EqOn ((C1.raw sign ⟨j.castSucc, α⟩).value rP.left)
      (vC1 (PacketAtom.raw (C := C1) sign ⟨j.castSucc, α⟩)) U1 := by
    intro y hy
    have hov := (C1.raw sign ⟨j.castSucc, α⟩).overlap rP.left rP1 hparentTag1
      ⟨hParentL hy.1, hWP1 hy.2⟩
    exact hov.trans (heqP1 hy.2).symm
  have hparentSide2 : EqOn ((C2.raw sign ⟨j.castSucc, α⟩).value rP.right)
      (vC2 (PacketAtom.raw (C := C2) sign ⟨j.castSucc, α⟩)) U2 := by
    intro y hy
    have hov := (C2.raw sign ⟨j.castSucc, α⟩).overlap rP.right rP2 hparentTag2
      ⟨hParentR hy.1, hWP2 hy.2⟩
    exact hov.trans (heqP2 hy.2).symm
  cases terms with
  | nil =>
    let v1 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y else 0
    let v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y else 0
    have hne : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ≠
        PacketAtom.raw sign ⟨j.castSucc, α⟩ := by
      intro h
      cases h
    have hparent1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
      assignment_contDiffOn rP.left hParentL (by
        intro _ _
        simp [v1, ite_eq_left rfl])
    have hparent2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩)) W :=
      assignment_contDiffOn rP.right hParentR (by
        intro _ _
        simp [v2, ite_eq_left rfl])
    have hlog1 : ContDiffOn ℝ (⊤ : ℕ∞) (v1 (PacketAtom.logarithm sign j j)) W :=
      (contDiffOn_const (c := (0 : ℂ))).congr (by
        intro y _
        simp [v1, ite_eq_right hne])
    have hlog2 : ContDiffOn ℝ (⊤ : ℕ∞) (v2 (PacketAtom.logarithm sign j j)) W :=
      (contDiffOn_const (c := (0 : ℂ))).congr (by
        intro y _
        simp [v2, ite_eq_right hne])
    have hchild1 : ∀ a ∈ ([] : List ℝ), ContDiffOn ℝ (⊤ : ℕ∞)
        (v1 (PacketAtom.raw sign (PacketLabel.child j α a))) W := by
      intro _ ha
      cases ha
    have hchild2 : ∀ a ∈ ([] : List ℝ), ContDiffOn ℝ (⊤ : ℕ∞)
        (v2 (PacketAtom.raw sign (PacketLabel.child j α a))) W := by
      intro _ ha
      cases ha
    have hsmooth1 := transition_eval_contDiffOn sign j α [] v1 hparent1 hlog1 hchild1
    have hsmooth2 := transition_eval_contDiffOn sign j α [] v2 hparent2 hlog2 hchild2
    have hadd : EqOn ((PacketFormula.transition sign j α []).eval v)
        (fun y => (PacketFormula.transition sign j α []).eval v1 y +
          (PacketFormula.transition sign j α []).eval v2 y) W := by
      intro y hy
      change (PacketFormula.transition sign j α []).eval v y =
        (PacketFormula.transition sign j α []).eval v1 y +
          (PacketFormula.transition sign j α []).eval v2 y
      rw [transition_eval, transition_eval, transition_eval]
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
      have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
        simp [v1, ite_eq_left rfl]
      have hv2 : v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := by
        simp [v2, ite_eq_left rfl]
      calc
        v (PacketAtom.raw sign ⟨j.castSucc, α⟩) y
            = (sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
                (C2.raw sign ⟨j.castSucc, α⟩)).value rP y := heqP hy
        _ = (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y +
              (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := rfl
        _ = v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y +
              v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y := by rw [hv1, hv2]
    rw [hjet word]
    have hsplit := transition_jet_add sign j α [] v v1 v2 hW hadd hsmooth1 hsmooth2
      word hWz
    have hleft : complexIndependentJet word
        ((PacketFormula.transition sign j α []).eval v1) (T.input z) =
        Φ1.jet word z := by
      rw [hjet1 word]
      have hfun : EqOn ((PacketFormula.transition sign j α []).eval v1)
          ((PacketFormula.transition sign j α []).eval vC1) U1 := by
        intro y hy
        rw [transition_eval, transition_eval]
        simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
        have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
            (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
          simp [v1, ite_eq_left rfl]
        exact hv1.trans (hparentSide1 hy)
      have hnear : (PacketFormula.transition sign j α []).eval v1 =ᶠ[𝓝 (T.input z)]
          (PacketFormula.transition sign j α []).eval vC1 := by
        filter_upwards [hU1.mem_nhds hUz1] with y hy
        exact hfun hy
      exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds
    have hright : complexIndependentJet word
        ((PacketFormula.transition sign j α []).eval v2) (T.input z) =
        Φ2.jet word z := by
      rw [hjet2 word]
      have hfun : EqOn ((PacketFormula.transition sign j α []).eval v2)
          ((PacketFormula.transition sign j α []).eval vC2) U2 := by
        intro y hy
        rw [transition_eval, transition_eval]
        simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
        have hv2 : v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
            (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := by
          simp [v2, ite_eq_left rfl]
        exact hv2.trans (hparentSide2 hy)
      have hnear : (PacketFormula.transition sign j α []).eval v2 =ᶠ[𝓝 (T.input z)]
          (PacketFormula.transition sign j α []).eval vC2 := by
        filter_upwards [hU2.mem_nhds hUz2] with y hy
        exact hfun hy
      exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds
    rw [hsplit, hleft, hright]
  | cons a0 rest =>
    have hlogEqFun : C2.logarithm sign j j = C1.logarithm sign j j :=
      hlogFun (List.cons_ne_nil a0 rest)
    have hLmem : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ∈
        (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift)
          sign j α (a0 :: rest)).atoms := by
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨a0, List.mem_cons_self (a := a0) (l := rest), Or.inl rfl⟩)
    obtain ⟨rLog, htagL, hWL, heqL⟩ := hreps _ hLmem
    have hLmem1 : PacketAtom.logarithm (C := C1) sign j j ∈
        (PacketFormula.transition (C := C1) sign j α (a0 :: rest)).atoms := by
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨a0, List.mem_cons_self (a := a0) (l := rest), Or.inl rfl⟩)
    obtain ⟨rLog1, htagL1, hWL1, heqL1⟩ := hreps1 _ hLmem1
    have hLmem2 : PacketAtom.logarithm (C := C2) sign j j ∈
        (PacketFormula.transition (C := C2) sign j α (a0 :: rest)).atoms := by
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨a0, List.mem_cons_self (a := a0) (l := rest), Or.inl rfl⟩)
    obtain ⟨rLogE, htagE, hWLE, heqE⟩ := hreps2 _ hLmem2
    let rLog2 : (C2.logarithm sign j j).Representative :=
      cast (congrArg LiftedFunction.Representative hlogEqFun.symm) rLog
    have hlogTag1 : (C1.logarithm sign j j).tag rLog =
        (C1.logarithm sign j j).tag rLog1 := by
      calc
        (C1.logarithm sign j j).tag rLog
            = ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).tag rLog := rfl
        _ = (E.logarithm sign j j).lift := htagL
        _ = (E1.logarithm sign j j).lift := hlogLift1
        _ = (C1.logarithm sign j j).tag rLog1 := htagL1.symm
    have hlogTag2 : (C2.logarithm sign j j).tag rLog2 =
        (C2.logarithm sign j j).tag rLogE := by
      calc
        (C2.logarithm sign j j).tag rLog2
            = (C1.logarithm sign j j).tag rLog := lifted_tag_of_eq hlogEqFun.symm rLog
        _ = ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).tag rLog := rfl
        _ = (E.logarithm sign j j).lift := htagL
        _ = (E2.logarithm sign j j).lift := hlogLift2
        _ = (C2.logarithm sign j j).tag rLogE := htagE.symm
    have hWL2 : W ⊆ (C2.logarithm sign j j).domain rLog2 := by
      intro y hy
      rw [show (C2.logarithm sign j j).domain rLog2 =
          (C1.logarithm sign j j).domain rLog from lifted_domain_of_eq hlogEqFun.symm rLog]
      exact hWL hy
    have hlogSide1 : EqOn
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog)
        (vC1 (PacketAtom.logarithm (C := C1) sign j j)) U1 := by
      intro y hy
      have hov := (C1.logarithm sign j j).overlap rLog rLog1 hlogTag1
        ⟨hWL hy.1, hWL1 hy.2⟩
      exact hov.trans (heqL1 hy.2).symm
    have hlogSide2 : EqOn
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog)
        (vC2 (PacketAtom.logarithm (C := C2) sign j j)) U2 := by
      intro y hy
      have hov := (C2.logarithm sign j j).overlap rLog2 rLogE hlogTag2
        ⟨hWL2 hy.1, hWLE hy.2⟩
      calc
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
            = (C2.logarithm sign j j).value rLog2 y :=
              (lifted_value_of_eq hlogEqFun.symm rLog y).symm
        _ = (C2.logarithm sign j j).value rLogE y := hov
        _ = vC2 (PacketAtom.logarithm (C := C2) sign j j) y := (heqE hy.2).symm
    have hCmem : ∀ b, b ∈ a0 :: rest →
        PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
            (PacketLabel.child j α b) ∈
          (PacketFormula.transition (C := sumPacketCore C1 C2 hfree hlift)
            sign j α (a0 :: rest)).atoms := by
      intro b hb
      refine (mem_transition_atoms sign j α (a0 :: rest) _).2
        (Or.inr ⟨b, hb, Or.inr rfl⟩)
    let hrep (b : ℝ) (hb : b ∈ a0 :: rest) :=
      hreps (PacketAtom.raw sign (PacketLabel.child j α b)) (hCmem b hb)
    let rC (b : ℝ) (hb : b ∈ a0 :: rest) : SumRepresentative
        (C1.raw sign (PacketLabel.child j α b))
        (C2.raw sign (PacketLabel.child j α b)) :=
      Classical.choose (hrep b hb)
    let leftAt : ℝ → ComplexSpace (n + k) → ℂ := fun b y =>
      @dite ℂ (b ∈ a0 :: rest) (Classical.propDecidable _)
        (fun hb => (C1.raw sign (PacketLabel.child j α b)).value (rC b hb).left y)
        (fun _ => 0)
    let rightAt : ℝ → ComplexSpace (n + k) → ℂ := fun b y =>
      @dite ℂ (b ∈ a0 :: rest) (Classical.propDecidable _)
        (fun hb => (C2.raw sign (PacketLabel.child j α b)).value (rC b hb).right y)
        (fun _ => 0)
    let v1 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y
      else if atom = PacketAtom.logarithm sign j j then
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
      else
        readMatchedChild sign j α (fun b => leftAt b y) atom (a0 :: rest)
    let v2 : PacketAtom (sumPacketCore C1 C2 hfree hlift) →
        ComplexSpace (n + k) → ℂ := fun atom y =>
      if atom = PacketAtom.raw sign ⟨j.castSucc, α⟩ then
        (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y
      else if atom = PacketAtom.logarithm sign j j then
        ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y
      else
        readMatchedChild sign j α (fun b => rightAt b y) atom (a0 :: rest)
    have hlogNe : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ≠
        PacketAtom.raw sign ⟨j.castSucc, α⟩ := by
      intro h
      cases h
    have hParent : EqOn (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((sumLifted (C1.raw sign ⟨j.castSucc, α⟩)
          (C2.raw sign ⟨j.castSucc, α⟩)).value rP) W := heqP
    have hParent1 : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((C1.raw sign ⟨j.castSucc, α⟩).value rP.left) W := by
      intro _ _
      simp [v1, ite_eq_left rfl]
    have hParent2 : EqOn (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        ((C2.raw sign ⟨j.castSucc, α⟩).value rP.right) W := by
      intro _ _
      simp [v2, ite_eq_left rfl]
    have hLog : EqOn (v (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := heqL
    have hLog1 : EqOn (v1 (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := by
      intro _ _
      simp [v1, ite_eq_right hlogNe]
    have hLog2 : EqOn (v2 (PacketAtom.logarithm sign j j))
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog) W := by
      intro _ _
      simp [v2, ite_eq_right hlogNe]
    have hChild : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((sumLifted (C1.raw sign (PacketLabel.child j α b))
          (C2.raw sign (PacketLabel.child j α b))).value (rC b hb)) W :=
      fun b hb => (Classical.choose_spec (hrep b hb)).2.2
    have hChild1 : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v1 (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((C1.raw sign (PacketLabel.child j α b)).value (rC b hb).left) W := by
      intro b hb y _
      have hneP := (parent_ne_child (C := sumPacketCore C1 C2 hfree hlift)
        sign j α b).symm
      have hneL : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
          (PacketLabel.child j α b) ≠
          PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j := by
        intro h
        cases h
      simp only [v1, ite_eq_right hneP, ite_eq_right hneL]
      rw [readMatchedChild_eq sign j α (fun c => leftAt c y) b (a0 :: rest) hb]
      simp only [leftAt]
      rw [dite_eq_left (h := Classical.propDecidable _) hb]
    have hChild2 : ∀ b (hb : b ∈ a0 :: rest), EqOn
        (v2 (PacketAtom.raw sign (PacketLabel.child j α b)))
        ((C2.raw sign (PacketLabel.child j α b)).value (rC b hb).right) W := by
      intro b hb y _
      have hneP := (parent_ne_child (C := sumPacketCore C1 C2 hfree hlift)
        sign j α b).symm
      have hneL : PacketAtom.raw (C := sumPacketCore C1 C2 hfree hlift) sign
          (PacketLabel.child j α b) ≠
          PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j := by
        intro h
        cases h
      simp only [v2, ite_eq_right hneP, ite_eq_right hneL]
      rw [readMatchedChild_eq sign j α (fun c => rightAt c y) b (a0 :: rest) hb]
      simp only [rightAt]
      rw [dite_eq_left (h := Classical.propDecidable _) hb]
    have hChildDom1 : ∀ b (hb : b ∈ a0 :: rest),
        W ⊆ (C1.raw sign (PacketLabel.child j α b)).domain (rC b hb).left :=
      fun b hb _ hy => ((Classical.choose_spec (hrep b hb)).2.1 hy).1
    have hChildDom2 : ∀ b (hb : b ∈ a0 :: rest),
        W ⊆ (C2.raw sign (PacketLabel.child j α b)).domain (rC b hb).right :=
      fun b hb _ hy => ((Classical.choose_spec (hrep b hb)).2.1 hy).2
    have hparentEq1 : EqOn (v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (vC1 (PacketAtom.raw (C := C1) sign ⟨j.castSucc, α⟩)) U1 := by
      intro y hy
      have hv1 : v1 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C1.raw sign ⟨j.castSucc, α⟩).value rP.left y := by
        simp [v1, ite_eq_left rfl]
      exact hv1.trans (hparentSide1 hy)
    have hparentEq2 : EqOn (v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (vC2 (PacketAtom.raw (C := C2) sign ⟨j.castSucc, α⟩)) U2 := by
      intro y hy
      have hv2 : v2 (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
          (C2.raw sign ⟨j.castSucc, α⟩).value rP.right y := by
        simp [v2, ite_eq_left rfl]
      exact hv2.trans (hparentSide2 hy)
    have hlogEq1 : EqOn (v1 (PacketAtom.logarithm sign j j))
        (vC1 (PacketAtom.logarithm (C := C1) sign j j)) U1 := by
      intro y hy
      have hv1 : v1 (PacketAtom.logarithm sign j j) y =
          ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y := by
        simp [v1, ite_eq_right hlogNe]
      exact hv1.trans (hlogSide1 hy)
    have hlogEq2 : EqOn (v2 (PacketAtom.logarithm sign j j))
        (vC2 (PacketAtom.logarithm (C := C2) sign j j)) U2 := by
      intro y hy
      have hv2 : v2 (PacketAtom.logarithm sign j j) y =
          ((sumPacketCore C1 C2 hfree hlift).logarithm sign j j).value rLog y := by
        simp [v2, ite_eq_right hlogNe]
      exact hv2.trans (hlogSide2 hy)
    have hchildEq1 : ∀ a ∈ a0 :: rest, EqOn
        (v1 (PacketAtom.raw sign (PacketLabel.child j α a)))
        (vC1 (PacketAtom.raw (C := C1) sign (PacketLabel.child j α a))) U1 := by
      intro a ha y hy
      have hCmem1 : PacketAtom.raw (C := C1) sign (PacketLabel.child j α a) ∈
          (PacketFormula.transition (C := C1) sign j α (a0 :: rest)).atoms := by
        refine (mem_transition_atoms sign j α (a0 :: rest) _).2
          (Or.inr ⟨a, ha, Or.inr rfl⟩)
      obtain ⟨rA, htagA, hWA, heqA⟩ := hreps1 _ hCmem1
      have htag : (C1.raw sign (PacketLabel.child j α a)).tag (rC a ha).left =
          (C1.raw sign (PacketLabel.child j α a)).tag rA := by
        calc
          (C1.raw sign (PacketLabel.child j α a)).tag (rC a ha).left
              = (sumLifted (C1.raw sign (PacketLabel.child j α a))
                  (C2.raw sign (PacketLabel.child j α a))).tag (rC a ha) := rfl
          _ = (E.raw sign (PacketLabel.child j α a)).lift :=
              (Classical.choose_spec (hrep a ha)).1
          _ = (E1.raw sign (PacketLabel.child j α a)).lift := hchildLift1 a ha
          _ = (C1.raw sign (PacketLabel.child j α a)).tag rA := htagA.symm
      have hov := (C1.raw sign (PacketLabel.child j α a)).overlap
          (rC a ha).left rA htag
          ⟨((Classical.choose_spec (hrep a ha)).2.1 hy.1).1, hWA hy.2⟩
      exact ((hChild1 a ha hy.1).trans hov).trans (heqA hy.2).symm
    have hchildEq2 : ∀ a ∈ a0 :: rest, EqOn
        (v2 (PacketAtom.raw sign (PacketLabel.child j α a)))
        (vC2 (PacketAtom.raw (C := C2) sign (PacketLabel.child j α a))) U2 := by
      intro a ha y hy
      have hCmem2 : PacketAtom.raw (C := C2) sign (PacketLabel.child j α a) ∈
          (PacketFormula.transition (C := C2) sign j α (a0 :: rest)).atoms := by
        refine (mem_transition_atoms sign j α (a0 :: rest) _).2
          (Or.inr ⟨a, ha, Or.inr rfl⟩)
      obtain ⟨rA, htagA, hWA, heqA⟩ := hreps2 _ hCmem2
      have htag : (C2.raw sign (PacketLabel.child j α a)).tag (rC a ha).right =
          (C2.raw sign (PacketLabel.child j α a)).tag rA := by
        calc
          (C2.raw sign (PacketLabel.child j α a)).tag (rC a ha).right
              = (C1.raw sign (PacketLabel.child j α a)).tag (rC a ha).left :=
                (rC a ha).tag_eq.symm
          _ = (sumLifted (C1.raw sign (PacketLabel.child j α a))
                (C2.raw sign (PacketLabel.child j α a))).tag (rC a ha) := rfl
          _ = (E.raw sign (PacketLabel.child j α a)).lift :=
              (Classical.choose_spec (hrep a ha)).1
          _ = (E2.raw sign (PacketLabel.child j α a)).lift := hchildLift2 a ha
          _ = (C2.raw sign (PacketLabel.child j α a)).tag rA := htagA.symm
      have hov := (C2.raw sign (PacketLabel.child j α a)).overlap
          (rC a ha).right rA htag
          ⟨((Classical.choose_spec (hrep a ha)).2.1 hy.1).2, hWA hy.2⟩
      exact ((hChild2 a ha hy.1).trans hov).trans (heqA hy.2).symm
    rw [hjet word]
    have hsplit := sumRaw_transition_jet_add C1 C2 hfree hlift sign j α (a0 :: rest)
      v v1 v2 rP hW hParent hParent1 hParent2 hParentL hParentR rC hChild hChild1
      hChild2 hChildDom1 hChildDom2 rLog hLog hLog1 hLog2 hWL word hWz
    have hleft : complexIndependentJet word
        ((PacketFormula.transition sign j α (a0 :: rest)).eval v1) (T.input z) =
        Φ1.jet word z := by
      rw [hjet1 word]
      exact transition_jet_crossCore sign j α (a0 :: rest) v1 vC1 hU1 hparentEq1 hlogEq1
        hchildEq1 word hUz1
    have hright : complexIndependentJet word
        ((PacketFormula.transition sign j α (a0 :: rest)).eval v2) (T.input z) =
        Φ2.jet word z := by
      rw [hjet2 word]
      exact transition_jet_crossCore sign j α (a0 :: rest) v2 vC2 hU2 hparentEq2 hlogEq2
        hchildEq2 word hUz2
    rw [hsplit, hleft, hright]

/-- The norm of that sum is at most the sum of the two input jets.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumFormulaTransition_jet_norm_cores
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {D D1 D2 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms) D1)
    (Φ2 : FormulaEvaluation E2 (PacketFormula.transition sign j α terms) D2)
    (hparentLift1 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E1.raw sign ⟨j.castSucc, α⟩).lift)
    (hparentLift2 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E2.raw sign ⟨j.castSucc, α⟩).lift)
    (hchildLift1 : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E1.raw sign (PacketLabel.child j α a)).lift)
    (hchildLift2 : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E2.raw sign (PacketLabel.child j α a)).lift)
    (hlogFun : terms ≠ [] → C2.logarithm sign j j = C1.logarithm sign j j)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D)
    (hz1 : z ∈ D1) (hz2 : z ∈ D2) :
    ‖Φ.jet word z‖ ≤ ‖Φ1.jet word z‖ + ‖Φ2.jet word z‖ := by
  rw [sumFormulaTransition_jet_eq_cores C1 C2 hfree hlift E E1 E2 sign j α terms Φ Φ1 Φ2
    hparentLift1 hparentLift2 hchildLift1 hchildLift2 hlogFun word hz hz1 hz2]
  exact norm_add_le _ _

/-- Those two input bounds add. The constants stay with the inputs.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumFormulaTransition_jet_exp_cores
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {D D1 D2 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms) D1)
    (Φ2 : FormulaEvaluation E2 (PacketFormula.transition sign j α terms) D2)
    (hparentLift1 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E1.raw sign ⟨j.castSucc, α⟩).lift)
    (hparentLift2 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E2.raw sign ⟨j.castSucc, α⟩).lift)
    (hchildLift1 : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E1.raw sign (PacketLabel.child j α a)).lift)
    (hchildLift2 : ∀ a ∈ terms, (E.raw sign (PacketLabel.child j α a)).lift =
      (E2.raw sign (PacketLabel.child j α a)).lift)
    (hlogFun : terms ≠ [] → C2.logarithm sign j j = C1.logarithm sign j j)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D)
    (hz1 : z ∈ D1) (hz2 : z ∈ D2) (K1 K2 B S : ℝ)
    (h1 : ‖Φ1.jet word z‖ ≤ K1 * Real.exp (-B * S))
    (h2 : ‖Φ2.jet word z‖ ≤ K2 * Real.exp (-B * S)) :
    ‖Φ.jet word z‖ ≤ (K1 + K2) * Real.exp (-B * S) := by
  calc
    ‖Φ.jet word z‖ ≤ ‖Φ1.jet word z‖ + ‖Φ2.jet word z‖ :=
      sumFormulaTransition_jet_norm_cores C1 C2 hfree hlift E E1 E2 sign j α terms Φ Φ1 Φ2
        hparentLift1 hparentLift2 hchildLift1 hchildLift2 hlogFun word hz hz1 hz2
    _ ≤ K1 * Real.exp (-B * S) + K2 * Real.exp (-B * S) := add_le_add h1 h2
    _ = (K1 + K2) * Real.exp (-B * S) :=
      (add_mul K1 K2 (Real.exp (-B * S))).symm

/-- The empty jet of a transition formula is the scalar transition remainder.
The current logarithm is the test's band logarithm. An empty child list has no
logarithm atom; the weight is rewritten only for a child that the sum reads.
Source: `04-calculus.tex:101–127`. -/
theorem transitionFormula_jet_eq_remainder
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ) {D : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms.toList) D)
    {z : ℂ} (hz : z ∈ D) (hroom : z ∈ (T.geometry.room sign j).domain) :
    Φ.jet [] z = E.transitionRemainder sign j α terms z := by
  obtain ⟨_W, v, _, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  have hpoint : Φ.jet [] z =
      (PacketFormula.transition sign j α terms.toList).eval v (T.input z) := by
    simpa [complexIndependentJet] using hjet []
  have hval : ∀ a ∈ (PacketFormula.transition sign j α terms.toList).atoms,
      v a (T.input z) = (a.evaluation E).jet [] z := by
    intro a ha
    obtain ⟨r, htag, hsub, heq⟩ := hreps a ha
    have hin : T.input z ∈ a.function.domain r := hsub hWz
    have hv : v a (T.input z) = a.function.value r (T.input z) := heq hWz
    have hrep : (a.evaluation E).jet [] z = a.function.value r (T.input z) := by
      simpa [complexIndependentJet] using
        evaluation_jet_at_representative (a.evaluation E) (Φ.atom_domains a ha hz)
          ⟨r, hin, htag⟩ []
    exact hv.trans hrep.symm
  rw [hpoint, transition_eval, PacketEvaluation.transitionRemainder]
  simp only [PacketEvaluation.rawValue]
  have hparent : v (PacketAtom.raw sign ⟨j.castSucc, α⟩) (T.input z) =
      (E.raw sign ⟨j.castSucc, α⟩).jet [] z := by
    have hv := hval _ ((mem_transition_atoms sign j α terms.toList _).2 (Or.inl rfl))
    simpa [PacketAtom.evaluation] using hv
  rw [hparent, Finset.sum_map_toList, neg_one_mul, sub_eq_add_neg]
  refine congrArg (fun t => (E.raw sign ⟨j.castSucc, α⟩).jet [] z + -t) ?_
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hmem : a ∈ terms.toList := Finset.mem_toList.mpr ha
  have hvlog := hval (PacketAtom.logarithm sign j j)
    ((mem_transition_atoms sign j α terms.toList _).2 (Or.inr ⟨a, hmem, Or.inl rfl⟩))
  have hvchild := hval (PacketAtom.raw sign (PacketLabel.child j α a))
    ((mem_transition_atoms sign j α terms.toList _).2 (Or.inr ⟨a, hmem, Or.inr rfl⟩))
  dsimp only [PacketAtom.evaluation] at hvlog hvchild
  rw [hvlog, hvchild, E.logarithm_identity sign j j z hroom]
  simp [BandDetermination.scale]

/-- On one test, the empty transition jets add because the scalar remainders add.
Source: `04-calculus.tex:101–127,184–196`. -/
theorem sumPacketCore_transitionFormula_jet (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : Finset ℝ)
    {D D1 D2 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms.toList) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms.toList) D1)
    (Φ2 : FormulaEvaluation E2 (PacketFormula.transition sign j α terms.toList) D2)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1) (hz2 : z ∈ D2)
    (hroom : z ∈ (T.geometry.room sign j).domain)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hliftC1 : ∀ a ∈ terms, (E1.raw sign (PacketLabel.child j α a)).lift =
      (E.raw sign (PacketLabel.child j α a)).lift)
    (hliftC2 : ∀ a ∈ terms, (E2.raw sign (PacketLabel.child j α a)).lift =
      (E.raw sign (PacketLabel.child j α a)).lift) :
    Φ.jet [] z = Φ1.jet [] z + Φ2.jet [] z := by
  have hparent : z ∈ E.domain sign ⟨j.castSucc, α⟩ := by
    simpa [PacketAtom.domain] using
      Φ.atom_domains _ ((mem_transition_atoms sign j α terms.toList _).2 (Or.inl rfl)) hz
  have hparent1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩ := by
    simpa [PacketAtom.domain] using
      Φ1.atom_domains _ ((mem_transition_atoms sign j α terms.toList _).2 (Or.inl rfl)) hz1
  have hparent2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩ := by
    simpa [PacketAtom.domain] using
      Φ2.atom_domains _ ((mem_transition_atoms sign j α terms.toList _).2 (Or.inl rfl)) hz2
  have hchild : ∀ a ∈ terms,
      z ∈ E.domain sign (PacketLabel.child j α a) ∧
        z ∈ E1.domain sign (PacketLabel.child j α a) ∧
          z ∈ E2.domain sign (PacketLabel.child j α a) := by
    intro a ha
    have hmem : a ∈ terms.toList := Finset.mem_toList.mpr ha
    refine ⟨?_, ?_, ?_⟩
    · simpa [PacketAtom.domain] using
        Φ.atom_domains _ ((mem_transition_atoms sign j α terms.toList _).2
          (Or.inr ⟨a, hmem, Or.inr rfl⟩)) hz
    · simpa [PacketAtom.domain] using
        Φ1.atom_domains _ ((mem_transition_atoms sign j α terms.toList _).2
          (Or.inr ⟨a, hmem, Or.inr rfl⟩)) hz1
    · simpa [PacketAtom.domain] using
        Φ2.atom_domains _ ((mem_transition_atoms sign j α terms.toList _).2
          (Or.inr ⟨a, hmem, Or.inr rfl⟩)) hz2
  rw [transitionFormula_jet_eq_remainder E sign j α terms Φ hz hroom,
    transitionFormula_jet_eq_remainder E1 sign j α terms Φ1 hz1 hroom,
    transitionFormula_jet_eq_remainder E2 sign j α terms Φ2 hz2 hroom]
  exact sumPacketCore_transitionRemainder C1 C2 hfree hlift E E1 E2 sign j α terms
    hparent hparent1 hparent2 hlift1 hlift2 hchild hliftC1 hliftC2

/-- Empty transition jets of the sum obey the sum of the input exponential bounds.
This is the undifferentiated word. A nonzero derivative word still differentiates
the exponential weights.
Source: `03-separation.tex:132–147`; `04-calculus.tex:101–127,184–196`. -/
theorem sumPacketCore_transitionFormula_norm (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : Finset ℝ)
    {D D1 D2 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.transition sign j α terms.toList) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.transition sign j α terms.toList) D1)
    (Φ2 : FormulaEvaluation E2 (PacketFormula.transition sign j α terms.toList) D2)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1) (hz2 : z ∈ D2)
    (hroom : z ∈ (T.geometry.room sign j).domain)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hliftC1 : ∀ a ∈ terms, (E1.raw sign (PacketLabel.child j α a)).lift =
      (E.raw sign (PacketLabel.child j α a)).lift)
    (hliftC2 : ∀ a ∈ terms, (E2.raw sign (PacketLabel.child j α a)).lift =
      (E.raw sign (PacketLabel.child j α a)).lift)
    {K1 K2 B S : ℝ}
    (h1 : ‖Φ1.jet [] z‖ ≤ K1 * Real.exp (-B * S))
    (h2 : ‖Φ2.jet [] z‖ ≤ K2 * Real.exp (-B * S)) :
    ‖Φ.jet [] z‖ ≤ (K1 + K2) * Real.exp (-B * S) := by
  rw [sumPacketCore_transitionFormula_jet C1 C2 hfree hlift E E1 E2 sign j α terms
    Φ Φ1 Φ2 hz hz1 hz2 hroom hlift1 hlift2 hliftC1 hliftC2]
  calc ‖Φ1.jet [] z + Φ2.jet [] z‖ ≤ ‖Φ1.jet [] z‖ + ‖Φ2.jet [] z‖ := norm_add_le _ _
    _ ≤ K1 * Real.exp (-B * S) + K2 * Real.exp (-B * S) := add_le_add h1 h2
    _ = (K1 + K2) * Real.exp (-B * S) := by ring

/-- A background join bound copies from the first summand. The collar of band
`j` lies in the next band, so both background jets are defined there.
Source: `04-calculus.tex:184–205`; `02-flags.tex:581–634`. -/
theorem sumPacketCore_background_join (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    {B : ℝ}
    (hbound : ‖(E1.background sign j l).jet [] z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤ B) :
    ‖(E.background sign j l).jet [] z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤ B := by
  have hnext : z ∈ (T.geometry.room sign ⟨j.val + 1, h⟩).domain :=
    T.geometry.entering_overlap sign ⟨j.val + 1, h⟩ (Nat.succ_pos _) hz
  rw [sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign j l hz.1 hliftj [],
    sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign ⟨j.val + 1, h⟩ l
      hnext hliftNext []]
  exact hbound

/-- A background fringe bound copies from the first summand. The fringe of
band `j` lies in the next band.
Source: `04-calculus.tex:184–205,291–312`; `02-flags.tex:581–634`. -/
theorem sumPacketCore_background_fringe (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    {B : ℝ}
    (hbound : ‖(E1.background sign j l).jet [] z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤ B) :
    ‖(E.background sign j l).jet [] z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤ B := by
  have hnext : z ∈ (T.geometry.room sign ⟨j.val + 1, h⟩).domain :=
    T.geometry.fringe_overlap sign j h hz
  rw [sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign j l hz.1 hliftj [],
    sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign ⟨j.val + 1, h⟩ l
      hnext hliftNext []]
  exact hbound

/-- An evaluation jet is real-differentiable where its domain is open and the
path input is real-differentiable. The jet matches one representative on a
neighborhood of the point. Source: `04-calculus.tex:90–109`. -/
theorem evaluation_jet_differentiableAt {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (hD : IsOpen D) {z : ℂ} (hz : z ∈ D)
    (hinput : DifferentiableAt ℝ input z)
    (word : List (ComplexDerivativeSlot d)) :
    DifferentiableAt ℝ (E.jet word) z := by
  obtain ⟨W, r, hW, hWz, _htag, hlocal⟩ := E.locally_represented z hz
  have hmem : input z ∈ g.domain r := (hlocal z ⟨hWz, hz⟩).1
  have hfun : E.jet word =ᶠ[𝓝 z]
      fun w => complexIndependentJet word (g.value r) (input w) := by
    filter_upwards [(hW.inter hD).mem_nhds ⟨hWz, hz⟩] with w hw
    exact (hlocal w hw).2 word
  have hjet : DifferentiableAt ℝ (complexIndependentJet word (g.value r)) (input z) :=
    ((independentJet_smooth (g.domain_open r) (g.smooth r) word).contDiffAt
      ((g.domain_open r).mem_nhds hmem)).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ
      (fun w => complexIndependentJet word (g.value r) (input w)) z :=
    hjet.comp z hinput
  exact (hcomp.hasFDerivAt.congr_of_eventuallyEq hfun).differentiableAt

/-- The packet input is real-differentiable on the common domain of the
ordinary test and the free logarithms. Source: `04-calculus.tex:95–109`. -/
theorem packetInput_differentiableAt {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {z : ℂ}
    (hz : z ∈ T.ordinary.domain ∩ T.path.domain) :
    DifferentiableAt ℝ T.input z := by
  have hord : DifferentiableAt ℝ T.ordinary.value z :=
    (((T.ordinary.holomorphic z hz.1).differentiableAt).hasFDerivAt.restrictScalars
      ℝ).differentiableAt
  have hfree : DifferentiableAt ℝ T.path.freeLog z :=
    (((T.path.freeLog_analytic z hz.2).differentiableAt).hasFDerivAt.restrictScalars
      ℝ).differentiableAt
  rw [differentiableAt_pi]
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa [PacketTest.input, Fin.append_left] using (differentiableAt_pi.mp hord) i
  · intro i
    have hlogi : DifferentiableAt ℝ (fun w => T.path.freeLog w i) z :=
      (differentiableAt_pi.mp hfree) i
    have hexp : DifferentiableAt ℝ Complex.exp (T.path.freeLog z i) :=
      (((Complex.differentiable_exp.differentiableAt (x := T.path.freeLog z i) :
          DifferentiableAt ℂ Complex.exp (T.path.freeLog z i)).hasFDerivAt).restrictScalars
        ℝ).differentiableAt
    have hcomp : DifferentiableAt ℝ (fun w => Complex.exp (T.path.freeLog w i)) z :=
      hexp.comp z hlogi
    simpa [PacketTest.input, Fin.append_right] using hcomp

/-- Raw jets of the sum agree with the sum of the input jets on a neighborhood
of a shared path point. Source: `04-calculus.tex:184–196`. -/
theorem sumPacketCore_raw_jet_nhds (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (hz : z ∈ E.domain sign α) (hz1 : z ∈ E1.domain sign α) (hz2 : z ∈ E2.domain sign α)
    (hlift1 : (E1.raw sign α).lift = (E.raw sign α).lift)
    (hlift2 : (E2.raw sign α).lift = (E.raw sign α).lift)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign α).jet word =ᶠ[𝓝 z]
      (E1.raw sign α).jet word + (E2.raw sign α).jet word := by
  obtain ⟨W, s, hW, hWz, htag, hlocal⟩ := (E.raw sign α).locally_represented z hz
  obtain ⟨W1, s1, hW1, hWz1, htag1, hlocal1⟩ := (E1.raw sign α).locally_represented z hz1
  obtain ⟨W2, s2, hW2, hWz2, htag2, hlocal2⟩ := (E2.raw sign α).locally_represented z hz2
  let U : Set ℂ := W ∩ W1 ∩ W2 ∩ E.domain sign α ∩ E1.domain sign α ∩ E2.domain sign α
  have hU : IsOpen U :=
    ((((hW.inter hW1).inter hW2).inter (E.domain_open sign α)).inter
      (E1.domain_open sign α)).inter (E2.domain_open sign α)
  have hzU : z ∈ U := ⟨⟨⟨⟨⟨hWz, hWz1⟩, hWz2⟩, hz⟩, hz1⟩, hz2⟩
  filter_upwards [hU.mem_nhds hzU] with w hw
  rcases hw with ⟨⟨⟨⟨⟨hwW, hwW1⟩, hwW2⟩, hwD⟩, hwD1⟩, hwD2⟩
  rw [Pi.add_apply]
  have hsum := (hlocal w ⟨hwW, hwD⟩).2 word
  have hleft := (hlocal1 w ⟨hwW1, hwD1⟩).2 word
  have hright := (hlocal2 w ⟨hwW2, hwD2⟩).2 word
  have hin : T.input w ∈ ((sumPacketCore C1 C2 hfree hlift).raw sign α).domain s :=
    (hlocal w ⟨hwW, hwD⟩).1
  have hmem1 : T.input w ∈ (C1.raw sign α).domain s1 := (hlocal1 w ⟨hwW1, hwD1⟩).1
  have hmem2 : T.input w ∈ (C2.raw sign α).domain s2 := (hlocal2 w ⟨hwW2, hwD2⟩).1
  let hr1 : RepresentativeAt (C1.raw sign α) (E.raw sign α).lift (T.input w) :=
    ⟨s1, hmem1, hlift1 ▸ htag1⟩
  let hr2 : RepresentativeAt (C2.raw sign α) (E.raw sign α).lift (T.input w) :=
    ⟨s2, hmem2, hlift2 ▸ htag2⟩
  rw [hsum, hleft, hright]
  have hin' : T.input w ∈ (sumLifted (C1.raw sign α) (C2.raw sign α)).domain s := hin
  have htagL : (C1.raw sign α).tag s.left = (E.raw sign α).lift := htag
  have htagR : (C2.raw sign α).tag s.right = (E.raw sign α).lift :=
    s.tag_eq.symm.trans htagL
  have hsplit := sumLifted_jet s word hin'
  have hraw : complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).raw sign α).value s) (T.input w) =
      complexIndependentJet word ((sumLifted (C1.raw sign α) (C2.raw sign α)).value s)
        (T.input w) := rfl
  rw [hraw, hsplit,
    representative_jet_eq (C1.raw sign α) ⟨s.left, hin'.1, htagL⟩ hr1 word,
    representative_jet_eq (C2.raw sign α) ⟨s.right, hin'.2, htagR⟩ hr2 word]

/-- A raw defect of the sum is the sum of the input defects. An independent
direction adds by the jets. The path direction adds once the packet input is
real-differentiable, so the jet functions add on a neighborhood.
Source: `03-separation.tex:174–205`; `04-calculus.tex:184–196`. -/
theorem sumPacketCore_raw_liftedDefect (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (hz : z ∈ E.domain sign α) (hz1 : z ∈ E1.domain sign α) (hz2 : z ∈ E2.domain sign α)
    (hlift1 : (E1.raw sign α).lift = (E.raw sign α).lift)
    (hlift2 : (E2.raw sign α).lift = (E.raw sign α).lift)
    (hinput : DifferentiableAt ℝ T.input z)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E.raw sign α) word direction z =
      liftedDefect (E1.raw sign α) word direction z +
        liftedDefect (E2.raw sign α) word direction z := by
  cases direction with
  | independent j =>
    simp only [liftedDefect]
    rw [sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign α hz hz1 hz2
        hlift1 hlift2 ((j, true) :: word),
      sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign α hz hz1 hz2
        hlift1 hlift2 ((j, false) :: word)]
    ring
  | path =>
    have hnhds := sumPacketCore_raw_jet_nhds C1 C2 hfree hlift E E1 E2 sign α
      hz hz1 hz2 hlift1 hlift2 word
    have hd1 := evaluation_jet_differentiableAt (E1.raw sign α) (E1.domain_open sign α)
      hz1 hinput word
    have hd2 := evaluation_jet_differentiableAt (E2.raw sign α) (E2.domain_open sign α)
      hz2 hinput word
    simp only [liftedDefect]
    rw [hnhds.fderiv_eq, fderiv_add hd1 hd2]
    simp only [add_apply]
    ring

/-- On a requested band the packet input is real-differentiable, so the raw
defect of the sum adds there. Source: `03-separation.tex:174–205`;
`04-calculus.tex:184–196`. -/
theorem sumPacketCore_raw_liftedDefect_on_room (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E.raw sign ⟨j.castSucc, α⟩) word direction z =
      liftedDefect (E1.raw sign ⟨j.castSucc, α⟩) word direction z +
        liftedDefect (E2.raw sign ⟨j.castSucc, α⟩) word direction z :=
  sumPacketCore_raw_liftedDefect C1 C2 hfree hlift E E1 E2 sign ⟨j.castSucc, α⟩
    (covered.1) (covered.2.1)
    (covered.2.2) hlift1 hlift2
    (packetInput_differentiableAt T
      ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩)
    word direction

/-- A band room is open: the start, the lower wall, and the upper wall are
strict inequalities of continuous functions. -/
theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hheight : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  have hlower : Continuous fun z : ℂ => B.lower z.re := B.continuous_lower.comp hre
  have hupper : Continuous fun z : ℂ => B.upper z.re := B.continuous_upper.comp hre
  have hset : B.domain =
      {z : ℂ | B.start < z.re} ∩
        ({z | B.lower z.re < signedHeight sign z} ∩
          {z | signedHeight sign z < B.upper z.re}) := by
    ext z
    simp [BandRoom.domain]
  rw [hset]
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt hlower hheight).inter (isOpen_lt hheight hupper))

/-- Two evaluations of one lifted function, at the same tag, have the same
jets on a neighborhood of a shared interior point. -/
theorem sameLift_jet_nhds {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 E2 : LiftedEvaluation g D input) (hD : IsOpen D) {z : ℂ} (hz : z ∈ D)
    (hlift : E1.lift = E2.lift) (word : List (ComplexDerivativeSlot d)) :
    E1.jet word =ᶠ[𝓝 z] E2.jet word := by
  obtain ⟨W1, s1, hW1, hWz1, htag1, hlocal1⟩ := E1.locally_represented z hz
  obtain ⟨W2, s2, hW2, hWz2, htag2, hlocal2⟩ := E2.locally_represented z hz
  let U : Set ℂ := W1 ∩ W2 ∩ D
  have hU : IsOpen U := (hW1.inter hW2).inter hD
  filter_upwards [hU.mem_nhds ⟨⟨hWz1, hWz2⟩, hz⟩] with w hw
  rcases hw with ⟨⟨hw1, hw2⟩, hwD⟩
  rw [(hlocal1 w ⟨hw1, hwD⟩).2 word, (hlocal2 w ⟨hw2, hwD⟩).2 word]
  exact representative_jet_eq g
    ⟨s1, (hlocal1 w ⟨hw1, hwD⟩).1, htag1⟩
    ⟨s2, (hlocal2 w ⟨hw2, hwD⟩).1, hlift.symm ▸ htag2⟩ word

/-- A defect of one lifted function is unchanged when the retained tag agrees.
The path direction uses neighborhood agreement of the jet, not a separate
derivative hypothesis. Source: `03-separation.tex:174–205`. -/
theorem sameLift_liftedDefect {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 E2 : LiftedEvaluation g D input) (hD : IsOpen D) {z : ℂ} (hz : z ∈ D)
    (hlift : E1.lift = E2.lift) (word : List (ComplexDerivativeSlot d))
    (direction : DefectDirection d) :
    liftedDefect E1 word direction z = liftedDefect E2 word direction z := by
  cases direction with
  | independent j =>
    simp only [liftedDefect]
    rw [sameLift_jet_eq E1 E2 hz hz hlift ((j, true) :: word),
      sameLift_jet_eq E1 E2 hz hz hlift ((j, false) :: word)]
  | path =>
    have hjet := sameLift_jet_nhds E1 E2 hD hz hlift word
    simp only [liftedDefect]
    rw [hjet.fderiv_eq]

/-- A background defect of the sum is the first summand's background defect.
The sum keeps that background. Source: `04-calculus.tex:184–205,245–277`. -/
theorem sumPacketCore_background_liftedDefect (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E.background sign j l) word direction z =
      liftedDefect (E1.background sign j l) word direction z :=
  sameLift_liftedDefect (E.background sign j l) (E1.background sign j l)
    (bandRoom_domain_open (T.geometry.room sign j)) hz
    ((E.background_lift sign j l).trans
      (hliftj.trans (E1.background_lift sign j l).symm)) word direction

/-- A logarithm defect of the sum is the first summand's logarithm defect. -/
theorem sumPacketCore_logarithm_liftedDefect (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E.logarithm sign j l) word direction z =
      liftedDefect (E1.logarithm sign j l) word direction z :=
  sameLift_liftedDefect (E.logarithm sign j l) (E1.logarithm sign j l)
    (bandRoom_domain_open (T.geometry.room sign j)) hz
    ((E.logarithm_lift sign j l).trans
      (hliftj.trans (E1.logarithm_lift sign j l).symm)) word direction

/-- Two evaluations of one lifted function, at the same tag, have the same
jets near a point that lies in both open domains. -/
theorem sameLift_jet_nhds_of_opens {d : ℕ} {g : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g D1 input) (E2 : LiftedEvaluation g D2 input)
    (hD1 : IsOpen D1) (hD2 : IsOpen D2) {z : ℂ} (hz1 : z ∈ D1) (hz2 : z ∈ D2)
    (hlift : E1.lift = E2.lift) (word : List (ComplexDerivativeSlot d)) :
    E1.jet word =ᶠ[𝓝 z] E2.jet word := by
  obtain ⟨W1, s1, hW1, hWz1, htag1, hlocal1⟩ := E1.locally_represented z hz1
  obtain ⟨W2, s2, hW2, hWz2, htag2, hlocal2⟩ := E2.locally_represented z hz2
  let U : Set ℂ := W1 ∩ W2 ∩ D1 ∩ D2
  have hU : IsOpen U := ((hW1.inter hW2).inter hD1).inter hD2
  filter_upwards [hU.mem_nhds ⟨⟨⟨hWz1, hWz2⟩, hz1⟩, hz2⟩] with w hw
  rcases hw with ⟨⟨⟨hw1, hw2⟩, hwD1⟩, hwD2⟩
  rw [(hlocal1 w ⟨hw1, hwD1⟩).2 word, (hlocal2 w ⟨hw2, hwD2⟩).2 word]
  exact representative_jet_eq g
    ⟨s1, (hlocal1 w ⟨hw1, hwD1⟩).1, htag1⟩
    ⟨s2, (hlocal2 w ⟨hw2, hwD2⟩).1, hlift.symm ▸ htag2⟩ word

/-- A defect of one lifted function is unchanged at a point of two open
domains when the retained tag agrees. Source: `03-separation.tex:174–205`. -/
theorem sameLift_liftedDefect_of_opens {d : ℕ} {g : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g D1 input) (E2 : LiftedEvaluation g D2 input)
    (hD1 : IsOpen D1) (hD2 : IsOpen D2) {z : ℂ} (hz1 : z ∈ D1) (hz2 : z ∈ D2)
    (hlift : E1.lift = E2.lift) (word : List (ComplexDerivativeSlot d))
    (direction : DefectDirection d) :
    liftedDefect E1 word direction z = liftedDefect E2 word direction z := by
  cases direction with
  | independent j =>
    simp only [liftedDefect]
    rw [sameLift_jet_eq E1 E2 hz1 hz2 hlift ((j, true) :: word),
      sameLift_jet_eq E1 E2 hz1 hz2 hlift ((j, false) :: word)]
  | path =>
    have hjet := sameLift_jet_nhds_of_opens E1 E2 hD1 hD2 hz1 hz2 hlift word
    simp only [liftedDefect]
    rw [hjet.fderiv_eq]

/-- A cutoff defect of the sum is the first summand's cutoff defect when both
cutoff domains are open. The sum keeps that cutoff. Openness is a hypothesis:
an evaluation does not record it. Source: `04-calculus.tex:184–205,245–277`. -/
theorem sumPacketCore_cutoff_liftedDefect (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (c : (sumPacketCore C1 C2 hfree hlift).Cutoff)
    (hD : IsOpen (E.cutoffDomain c)) (hD1 : IsOpen (E1.cutoffDomain c))
    {z : ℂ} (hz : z ∈ E.cutoffDomain c) (hz1 : z ∈ E1.cutoffDomain c)
    (hliftc : (E.cutoff c).lift = (E1.cutoff c).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E.cutoff c) word direction z =
      liftedDefect (E1.cutoff c) word direction z :=
  sameLift_liftedDefect_of_opens (E.cutoff c) (E1.cutoff c) hD hD1 hz hz1 hliftc
    word direction

/-- A background-tree defect of the sum is the first summand's defect when
both background-tree domains are open. Openness is a hypothesis. -/
theorem sumPacketCore_backgroundRaw_liftedDefect (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val)
    (hD : IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)) {z : ℂ}
    (hz : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E.backgroundRaw l sign ⟨j.castSucc, α⟩) word direction z =
      liftedDefect (E1.backgroundRaw l sign ⟨j.castSucc, α⟩) word direction z :=
  sameLift_liftedDefect_of_opens (E.backgroundRaw l sign ⟨j.castSucc, α⟩)
    (E1.backgroundRaw l sign ⟨j.castSucc, α⟩) hD hD1 hz hz1
    ((E.backgroundRaw_lift l sign j α).trans
      (hliftj.trans (E1.backgroundRaw_lift l sign j α).symm)) word direction

/-- A source mechanism of the first summand is a source mechanism of the sum.
The sum keeps that summand's cutoff index. The second summand's cutoff is a
different index type. Source: `03-separation.tex:174–204`;
`04-calculus.tex:184–205`. -/
def sumSourceMechanism (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (j : Fin m) :
    SourceMechanism C1 j → SourceMechanism (sumPacketCore C1 C2 hfree hlift) j
  | .cutoff rule node earlier dependent child_later cosine later =>
    .cutoff rule node earlier dependent child_later cosine later
  | .join node earlier => .join node earlier

theorem sumSourceMechanism_baseline (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {j : Fin m}
    (M : SourceMechanism C1 j) (sign : Bool) (z : ℂ) :
    (sumSourceMechanism C1 C2 hfree hlift j M).baseline sign T z =
      M.baseline sign T z := by
  cases M with
  | join i earlier =>
    simp only [SourceMechanism.baseline, sumSourceMechanism]
  | cutoff rule node earlier dependent child_later cosine later =>
    cases cosine <;>
      simp only [SourceMechanism.baseline, sumSourceMechanism]

/-- Cutoff regions agree when the sum evaluation uses the first summand's
cutoff domain and the same cutoff tag. Join regions are the same collars. -/
theorem sumSourceMechanism_region (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    {j : Fin m} (M : SourceMechanism C1 j) (sign : Bool) (z : ℂ) :
    z ∈ SourceMechanism.region E1 sign M ↔
      z ∈ SourceMechanism.region E sign (sumSourceMechanism C1 C2 hfree hlift j M) := by
  cases M with
  | join i earlier =>
    simp only [SourceMechanism.region, sumSourceMechanism]
  | cutoff rule node earlier dependent child_later cosine later =>
    simp only [SourceMechanism.region, sumSourceMechanism]
    constructor
    · rintro ⟨hz1, slot, hjet⟩
      have hz : z ∈ E.cutoffDomain rule := by
        rw [hdom rule]
        exact hz1
      refine ⟨hz, slot, ?_⟩
      rw [sumPacketCore_cutoff_jet C1 C2 hfree hlift E E1 rule hz hz1 (hliftc rule) [slot]]
      exact hjet
    · rintro ⟨hz, slot, hjet⟩
      have hz1 : z ∈ E1.cutoffDomain rule := by
        rw [← hdom rule]
        exact hz
      refine ⟨hz1, slot, ?_⟩
      rw [← sumPacketCore_cutoff_jet C1 C2 hfree hlift E E1 rule hz hz1 (hliftc rule) [slot]]
      exact hjet

/-- The same supported value, read on the sum. The numerical bounds do not
change: the test, and therefore the baseline, is the test of the first
summand. -/
def sumPacketSource (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E1 sign j H) :
    PacketSource E sign j H where
  mechanism := sumSourceMechanism C1 C2 hfree hlift j S.mechanism
  value := S.value
  support := by
    intro z hz
    exact (sumSourceMechanism_region C1 C2 hfree hlift E E1 hdom hliftc
      S.mechanism sign z).mp (S.support hz)
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    have hbase := sumSourceMechanism_baseline (T := T) C1 C2 hfree hlift S.mechanism sign z
    simpa [hbase] using S.cost_comparison z hz hready hne
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

/-- A background source list of the first summand is a source list of the sum.
The defect copies, and each supported term keeps its value and its precision.
Source: `03-separation.tex:174–205`; `04-calculus.tex:184–205,245–277`. -/
def sumPacketCore_background_sourceDecomposition (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (S : SourceDecomposition E1 sign j (.background sign j l) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j) :
    SourceDecomposition E sign j (.background sign j l) word direction H where
  count := S.count
  source q := sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S.source q)
  atom_domain := fun _ hz => hz.1.1.1
  exact_sum := by
    intro z hz
    have hdef := sumPacketCore_background_liftedDefect C1 C2 hfree hlift E E1 sign j l
      hz.1.1.1 hliftj word direction
    exact hdef.trans (S.exact_sum z hz)
  root_count := S.root_count

/-- A logarithm source list of the first summand is a source list of the sum. -/
def sumPacketCore_logarithm_sourceDecomposition (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (S : SourceDecomposition E1 sign j (.logarithm sign j l) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j) :
    SourceDecomposition E sign j (.logarithm sign j l) word direction H where
  count := S.count
  source q := sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S.source q)
  atom_domain := fun _ hz => hz.1.1.1
  exact_sum := by
    intro z hz
    have hdef := sumPacketCore_logarithm_liftedDefect C1 C2 hfree hlift E E1 sign j l
      hz.1.1.1 hliftj word direction
    exact hdef.trans (S.exact_sum z hz)
  root_count := S.root_count

/-- A cutoff source list of the first summand is a source list of the sum when
both cutoff domains are open and the sum uses that cutoff. -/
def sumPacketCore_cutoff_sourceDecomposition (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m)
    (c : (sumPacketCore C1 C2 hfree hlift).Cutoff)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (S : SourceDecomposition E1 sign j (.cutoff c) word direction H)
    (hD : IsOpen (E.cutoffDomain c)) (hD1 : IsOpen (E1.cutoffDomain c))
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift) :
    SourceDecomposition E sign j (.cutoff c) word direction H where
  count := S.count
  source q := sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S.source q)
  atom_domain := by
    simp only [PacketAtom.domain]
    intro z hz
    have hz1 : z ∈ E1.cutoffDomain c := by
      simpa [PacketAtom.domain] using S.atom_domain hz
    exact (hdom c).symm ▸ hz1
  exact_sum := by
    intro z hz
    have hz1 : z ∈ E1.cutoffDomain c := by
      simpa [PacketAtom.domain] using S.atom_domain hz
    have hzE : z ∈ E.cutoffDomain c := (hdom c).symm ▸ hz1
    have hdef := sumPacketCore_cutoff_liftedDefect C1 C2 hfree hlift E E1 c hD hD1
      hzE hz1 (hliftc c) word direction
    exact hdef.trans (S.exact_sum z hz)
  root_count := S.root_count

/-- A background-tree source list of the first summand is a source list of the
sum when both background-tree domains are open and the room sits in the sum's
domain. -/
def sumPacketCore_backgroundRaw_sourceDecomposition (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (S : SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      word direction H)
    (hD : IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hsub : (T.geometry.room sign j).domain ⊆
      E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j) :
    SourceDecomposition E sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      word direction H where
  count := S.count
  source q := sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S.source q)
  atom_domain := fun _ hz => hsub hz.1.1.1
  exact_sum := by
    intro z hz
    have hz1 : z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
      simpa [PacketAtom.domain] using S.atom_domain hz
    have hdef := sumPacketCore_backgroundRaw_liftedDefect C1 C2 hfree hlift E E1 l
      sign j α hD hD1 (hsub hz.1.1.1) hz1 hliftj word direction
    exact hdef.trans (S.exact_sum z hz)
  root_count := S.root_count

private theorem atom_rep_exists
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (a : PacketAtom C) (z : ℂ) (hz : z ∈ a.domain E) :
    ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧
        a.function.tag r = (a.evaluation E).lift := by
  cases a with
  | raw sign α =>
    obtain ⟨W, r, _, hWz, htag, hlocal⟩ := (E.raw sign α).locally_represented z hz
    exact ⟨r, (hlocal z ⟨hWz, hz⟩).1, htag⟩
  | backgroundRaw l sign α =>
    obtain ⟨W, r, _, hWz, htag, hlocal⟩ :=
      (E.backgroundRaw l sign α).locally_represented z hz
    exact ⟨r, (hlocal z ⟨hWz, hz⟩).1, htag⟩
  | background sign j l =>
    obtain ⟨W, r, _, hWz, htag, hlocal⟩ :=
      (E.background sign j l).locally_represented z hz
    exact ⟨r, (hlocal z ⟨hWz, hz⟩).1, htag⟩
  | logarithm sign j l =>
    obtain ⟨W, r, _, hWz, htag, hlocal⟩ :=
      (E.logarithm sign j l).locally_represented z hz
    exact ⟨r, (hlocal z ⟨hWz, hz⟩).1, htag⟩
  | cutoff c =>
    obtain ⟨W, r, _, hWz, htag, hlocal⟩ := (E.cutoff c).locally_represented z hz
    exact ⟨r, (hlocal z ⟨hWz, hz⟩).1, htag⟩

private def chosenAtomRep
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (a : PacketAtom C) (z : ℂ) (hz : z ∈ a.domain E) :
    a.function.Representative :=
  Classical.choose (atom_rep_exists E a z hz)

private theorem chosenAtomRep_spec
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (a : PacketAtom C) (z : ℂ) (hz : z ∈ a.domain E) :
    T.input z ∈ a.function.domain (chosenAtomRep E a z hz) ∧
      a.function.tag (chosenAtomRep E a z hz) = (a.evaluation E).lift :=
  Classical.choose_spec (atom_rep_exists E a z hz)

private theorem formula_sum_regular {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (h : ∀ f ∈ fs, ∀ x, f.RegularAt v x) :
    ∀ x, (PacketFormula.sum fs).RegularAt v x := by
  induction fs with
  | nil =>
    intro x
    simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    intro x
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.RegularAt]
    exact ⟨h f (List.mem_cons_self (a := f) (l := fs)) x,
      ih (fun g hg => h g (List.mem_cons_of_mem f hg)) x⟩

private theorem transition_regular {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.RegularAt]
  refine ⟨trivial, trivial, ?_⟩
  refine formula_sum_regular _ v ?_ x
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  simp [PacketFormula.RegularAt]

/-- Points where the parent, the current logarithm, and every retained child
are on the evaluation. Source: `04-calculus.tex:101–127,291–312`. -/
def transitionFormulaDomain {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C : PacketCore Tag F n b} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : Finset ℝ) : Set ℂ :=
  (T.geometry.room sign j).domain ∩
    E.domain sign ⟨j.castSucc, α⟩ ∩
      {z | ∀ a ∈ terms, z ∈ E.domain sign (PacketLabel.child j α a)}

/-- Local representatives of the parent, the current logarithm, and the retained
children determine every independent jet of the transition formula. The empty
word is the scalar remainder. A nonzero word differentiates the exponential
weights. Source: `04-calculus.tex:101–127,291–312`. -/
def transitionFormulaEvaluation
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ) :
    FormulaEvaluation E (PacketFormula.transition sign j α terms.toList)
      (transitionFormulaDomain E sign j α terms) := by
  classical
  let atomValue : ℂ → PacketAtom C → ComplexSpace (n + k) → ℂ := fun z a x =>
    if hza : z ∈ a.domain E then
      a.function.value (chosenAtomRep E a z hza) x
    else
      0
  let formulaJet : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ := fun word z =>
    if hz : z ∈ transitionFormulaDomain E sign j α terms then
      complexIndependentJet word
        ((PacketFormula.transition sign j α terms.toList).eval (atomValue z))
        (T.input z)
    else
      0
  refine {
    atom_domains := ?_
    jet := formulaJet
    local_formula := ?_ }
  · intro a ha z hz
    rcases (mem_transition_atoms sign j α terms.toList a).1 ha with hc | ⟨t, ht, hc⟩
    · subst hc
      simpa [PacketAtom.domain] using hz.1.2
    · rcases hc with hc | hc
      · subst hc
        simpa [PacketAtom.domain] using hz.1.1
      · subst hc
        simpa [PacketAtom.domain] using hz.2 t (Finset.mem_toList.mp ht)
  · intro z hz
    have hP : z ∈ (PacketAtom.raw sign ⟨j.castSucc, α⟩).domain E := hz.1.2
    have hL : z ∈ (PacketAtom.logarithm sign j j).domain E := hz.1.1
    have hC : ∀ a, a ∈ terms →
        z ∈ (PacketAtom.raw sign (PacketLabel.child j α a)).domain E :=
      fun a ha => hz.2 a ha
    let childDom : {a : ℝ // a ∈ terms} → Set (ComplexSpace (n + k)) := fun a =>
      (PacketAtom.raw sign (PacketLabel.child j α a.1)).function.domain
        (chosenAtomRep E (PacketAtom.raw sign (PacketLabel.child j α a.1)) z (hC a.1 a.2))
    let W : Set (ComplexSpace (n + k)) :=
      (PacketAtom.raw sign ⟨j.castSucc, α⟩).function.domain
          (chosenAtomRep E (PacketAtom.raw sign ⟨j.castSucc, α⟩) z hP) ∩
        (PacketAtom.logarithm sign j j).function.domain
          (chosenAtomRep E (PacketAtom.logarithm sign j j) z hL) ∩
        ⋂ a ∈ terms.attach, childDom a
    let v := atomValue z
    refine ⟨W, v, ?_, ?_, ?_, ?_, ?_⟩
    · refine (IsOpen.inter ?_ ?_).inter ?_
      · exact (PacketAtom.raw sign ⟨j.castSucc, α⟩).function.domain_open _
      · exact (PacketAtom.logarithm sign j j).function.domain_open _
      · exact isOpen_biInter_finset fun a _ =>
          (PacketAtom.raw sign (PacketLabel.child j α a.1)).function.domain_open
            (chosenAtomRep E (PacketAtom.raw sign (PacketLabel.child j α a.1)) z (hC a.1 a.2))
    · refine ⟨⟨(chosenAtomRep_spec E _ z hP).1, (chosenAtomRep_spec E _ z hL).1⟩, ?_⟩
      refine mem_biInter ?_
      intro a _
      exact (chosenAtomRep_spec E _ z (hC a.1 a.2)).1
    · intro atom hatom
      rcases (mem_transition_atoms sign j α terms.toList atom).1 hatom with hc | ⟨t, ht, hc⟩
      · subst hc
        refine ⟨chosenAtomRep E (PacketAtom.raw sign ⟨j.castSucc, α⟩) z hP,
          (chosenAtomRep_spec E (PacketAtom.raw sign ⟨j.castSucc, α⟩) z hP).2, ?_, ?_⟩
        · intro x hx
          exact hx.1.1
        · intro x _
          unfold v atomValue
          rw [dite_eq_left hP]
      · rcases hc with hc | hc
        · subst hc
          refine ⟨chosenAtomRep E (PacketAtom.logarithm sign j j) z hL,
            (chosenAtomRep_spec E (PacketAtom.logarithm sign j j) z hL).2, ?_, ?_⟩
          · intro x hx
            exact hx.1.2
          · intro x _
            unfold v atomValue
            rw [dite_eq_left hL]
        · subst hc
          have ht' : t ∈ terms := Finset.mem_toList.mp ht
          refine ⟨chosenAtomRep E (PacketAtom.raw sign (PacketLabel.child j α t)) z (hC t ht'),
            (chosenAtomRep_spec E (PacketAtom.raw sign (PacketLabel.child j α t)) z
              (hC t ht')).2, ?_, ?_⟩
          · intro x hx
            exact biInter_subset_of_mem (Finset.mem_attach terms ⟨t, ht'⟩) hx.2
          · intro x _
            unfold v atomValue
            rw [dite_eq_left (hC t ht')]
    · intro x _
      exact transition_regular sign j α terms.toList v x
    · intro word
      unfold formulaJet
      rw [dite_eq_left hz]

/-- The empty jet of this transition evaluation is the scalar remainder.
Source: `04-calculus.tex:101–127`. -/
theorem transitionFormulaEvaluation_jet_eq_remainder
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ) {z : ℂ}
    (hz : z ∈ transitionFormulaDomain E sign j α terms) :
    (transitionFormulaEvaluation E sign j α terms).jet [] z =
      E.transitionRemainder sign j α terms z :=
  transitionFormula_jet_eq_remainder E sign j α terms
    (transitionFormulaEvaluation E sign j α terms) hz hz.1.1

/-- The transition formula on the common-cutoff union of two child sets.
Its empty jet is the scalar remainder of that union. A nonzero word
differentiates the exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
def sumPrefixTransitionFormulaEvaluation
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff) :
    FormulaEvaluation E
      (PacketFormula.transition sign j α (sumPrefixTruncation P1 P2 hcut).terms.toList)
      (transitionFormulaDomain E sign j α (sumPrefixTruncation P1 P2 hcut).terms) :=
  transitionFormulaEvaluation E sign j α (sumPrefixTruncation P1 P2 hcut).terms

/-- The empty jet on that union is the scalar remainder of the union.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_jet_eq_remainder
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff) {z : ℂ}
    (hz : z ∈ transitionFormulaDomain E sign j α
      (sumPrefixTruncation P1 P2 hcut).terms) :
    (sumPrefixTransitionFormulaEvaluation C1 C2 hfree hlift E sign j α M P1 P2 hcut).jet [] z =
      E.transitionRemainder sign j α (sumPrefixTruncation P1 P2 hcut).terms z :=
  transitionFormulaEvaluation_jet_eq_remainder E sign j α _ hz

private theorem not_mem_left_children
    {T1 T2 : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ}
    (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation T2 sign j α M)
    (hcut : P1.cutoff = P2.cutoff) {a : ℝ}
    (ha : a ∈ P1.terms ∪ P2.terms) (h1 : a ∉ P1.terms) :
    a ∉ T1.children sign j α := by
  intro hchild
  have ha2 : a ∈ P2.terms := (Finset.mem_union.mp ha).resolve_left h1
  have hlt1 : a < P1.cutoff := by
    rw [hcut]
    exact ((P2.exact_terms a).mp ha2).2
  exact h1 ((P1.exact_terms a).mpr ⟨hchild, hlt1⟩)

private theorem not_mem_right_children
    {T1 T2 : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ}
    (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation T2 sign j α M)
    (hcut : P1.cutoff = P2.cutoff) {a : ℝ}
    (ha : a ∈ P1.terms ∪ P2.terms) (h2 : a ∉ P2.terms) :
    a ∉ T2.children sign j α := by
  intro hchild
  have ha1 : a ∈ P1.terms := (Finset.mem_union.mp ha).resolve_right h2
  have hlt2 : a < P2.cutoff := by
    rw [← hcut]
    exact ((P1.exact_terms a).mp ha1).2
  exact h2 ((P2.exact_terms a).mpr ⟨hchild, hlt2⟩)

/-- An absent child has empty raw jet zero wherever that child is evaluated.
Source: `04-calculus.tex:90–100`. -/
theorem packetEvaluation_absentChild_jet
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    {z : ℂ} (hmiss : a ∉ C.tree.children sign j α)
    (hz : z ∈ E.domain sign (PacketLabel.child j α a)) :
    (E.raw sign (PacketLabel.child j α a)).jet [] z = 0 := by
  obtain ⟨_W, s, _, hW, htag, hlocal⟩ :=
    (E.raw sign (PacketLabel.child j α a)).locally_represented z hz
  have hpt : T.input z ∈ (C.raw sign (PacketLabel.child j α a)).domain s :=
    (hlocal z ⟨hW, hz⟩).1
  rw [evaluation_jet_at_representative
    (E.raw sign (PacketLabel.child j α a)) hz ⟨s, hpt, htag⟩ []]
  simp only [complexIndependentJet]
  exact C.absent_raw sign j α a hmiss s (T.input z) hpt

/-- Every independent derivative of the zero function vanishes. -/
private theorem independentJet_const_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- Every independent jet of an absent child vanishes. Its representative is
identically zero on an open domain, so a nonzero word does not revive it.
This is the raw jet, not a differentiated transition weight.
Source: `04-calculus.tex:90–109`. -/
theorem packetEvaluation_absentChild_jet_word
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hmiss : a ∉ C.tree.children sign j α)
    (hz : z ∈ E.domain sign (PacketLabel.child j α a)) :
    (E.raw sign (PacketLabel.child j α a)).jet word z = 0 := by
  obtain ⟨_W, s, _, hW, htag, hlocal⟩ :=
    (E.raw sign (PacketLabel.child j α a)).locally_represented z hz
  have hpt : T.input z ∈ (C.raw sign (PacketLabel.child j α a)).domain s :=
    (hlocal z ⟨hW, hz⟩).1
  have hzero :
      (C.raw sign (PacketLabel.child j α a)).value s =ᶠ[𝓝 (T.input z)]
        (0 : ComplexSpace (n + k) → ℂ) := by
    filter_upwards [((C.raw sign (PacketLabel.child j α a)).domain_open s).mem_nhds hpt]
      with y hy
    exact C.absent_raw sign j α a hmiss s y hy
  rw [evaluation_jet_at_representative
      (E.raw sign (PacketLabel.child j α a)) hz ⟨s, hpt, htag⟩ word,
    (complexIndependentJet_eventuallyEq hzero word).self_of_nhds,
    independentJet_const_zero]
  rfl

/-- A weighted absent child is the zero function on its representative domain.
Every ambient jet of that one term vanishes. A kept child still carries the
differentiated exponential weight. Source: `04-calculus.tex:101–127`. -/
theorem absentChild_weightedTerm_jet
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (hmiss : a ∉ C.tree.children sign j α)
    (s : (C.raw sign (PacketLabel.child j α a)).Representative)
    (L : ComplexSpace (n + k) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ (C.raw sign (PacketLabel.child j α a)).domain s) :
    complexIndependentJet word
      (fun y => Complex.exp ((-(a : ℂ)) * Complex.exp (L y)) *
        (C.raw sign (PacketLabel.child j α a)).value s y) x = 0 := by
  have hzero :
      (fun y => Complex.exp ((-(a : ℂ)) * Complex.exp (L y)) *
        (C.raw sign (PacketLabel.child j α a)).value s y) =ᶠ[𝓝 x]
        (0 : ComplexSpace (n + k) → ℂ) := by
    filter_upwards [((C.raw sign (PacketLabel.child j α a)).domain_open s).mem_nhds hx]
      with y hy
    rw [C.absent_raw sign j α a hmiss s y hy]
    exact mul_zero _
  rw [(complexIndependentJet_eventuallyEq hzero word).self_of_nhds,
    independentJet_const_zero]
  rfl

/-- A transition weight times a child assignment has vanishing ambient jets
when that assignment agrees on an open set with an absent representative.
Source: `04-calculus.tex:101–127`. -/
theorem transition_weightedTerm_jet_absent
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (hmiss : a ∉ C.tree.children sign j α)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (s : (C.raw sign (PacketLabel.child j α a)).Representative)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hsub : W ⊆ (C.raw sign (PacketLabel.child j α a)).domain s)
    (heq : EqOn (v (PacketAtom.raw sign (PacketLabel.child j α a)))
      ((C.raw sign (PacketLabel.child j α a)).value s) W)
    (word : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ W) :
    complexIndependentJet word
      (fun y => Complex.exp ((-(a : ℂ)) * Complex.exp
          (v (PacketAtom.logarithm sign j j) y)) *
        v (PacketAtom.raw sign (PacketLabel.child j α a)) y) x = 0 := by
  have hprod :
      (fun y => Complex.exp ((-(a : ℂ)) * Complex.exp
          (v (PacketAtom.logarithm sign j j) y)) *
        v (PacketAtom.raw sign (PacketLabel.child j α a)) y) =ᶠ[𝓝 x]
        (fun y => Complex.exp ((-(a : ℂ)) * Complex.exp
          (v (PacketAtom.logarithm sign j j) y)) *
        (C.raw sign (PacketLabel.child j α a)).value s y) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    rw [heq hy]
  rw [(complexIndependentJet_eventuallyEq hprod word).self_of_nhds,
    absentChild_weightedTerm_jet sign j α a hmiss s
      (v (PacketAtom.logarithm sign j j)) word (hsub hx)]

/-- Dropping absent children does not change any transition-formula jet.
Each dropped weight is the zero function on the representative neighborhood.
The children that remain still carry differentiated exponential weights.
Source: `04-calculus.tex:101–127,291–312`. -/
theorem transitionFormula_jet_drop_absent
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms terms' : Finset ℝ) (hsub : terms' ⊆ terms)
    (hmiss : ∀ a ∈ terms, a ∉ terms' → a ∉ C.tree.children sign j α)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ transitionFormulaDomain E sign j α terms) :
    (transitionFormulaEvaluation E sign j α terms).jet word z =
      (transitionFormulaEvaluation E sign j α terms').jet word z := by
  have hz' : z ∈ transitionFormulaDomain E sign j α terms' :=
    ⟨hz.1, fun a ha => hz.2 a (hsub ha)⟩
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ :=
    (transitionFormulaEvaluation E sign j α terms).local_formula z hz
  obtain ⟨W', v', hW', hWz', hreps', _, hjet'⟩ :=
    (transitionFormulaEvaluation E sign j α terms').local_formula z hz'
  have hagree {atom : PacketAtom C}
      (hatom : atom ∈ (PacketFormula.transition sign j α terms.toList).atoms)
      (hatom' : atom ∈ (PacketFormula.transition sign j α terms'.toList).atoms) :
      EqOn (v atom) (v' atom) (W ∩ W') := by
    obtain ⟨r, htag, hWsub, heq⟩ := hreps atom hatom
    obtain ⟨r', htag', hWsub', heq'⟩ := hreps' atom hatom'
    intro y hy
    have hval := atom.function.overlap r r' (htag.trans htag'.symm)
      ⟨hWsub hy.1, hWsub' hy.2⟩
    exact (heq hy.1).trans (hval.trans (heq' hy.2).symm)
  suffices hfun :
      (PacketFormula.transition sign j α terms.toList).eval v =ᶠ[𝓝 (T.input z)]
        (PacketFormula.transition sign j α terms'.toList).eval v' by
    rw [hjet word, hjet' word,
      (complexIndependentJet_eventuallyEq hfun word).self_of_nhds]
  filter_upwards [hW.mem_nhds hWz, hW'.mem_nhds hWz'] with y hy hy'
  rw [transition_eval, transition_eval, Finset.sum_map_toList, Finset.sum_map_toList]
  have hparent : v (PacketAtom.raw sign ⟨j.castSucc, α⟩) y =
      v' (PacketAtom.raw sign ⟨j.castSucc, α⟩) y :=
    hagree
      ((mem_transition_atoms sign j α terms.toList _).2 (Or.inl rfl))
      ((mem_transition_atoms sign j α terms'.toList _).2 (Or.inl rfl))
      ⟨hy, hy'⟩
  have hzero (t : ℝ) (ht : t ∈ terms) (hnot : t ∉ terms') :
      Complex.exp ((-(t : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) y)) *
        v (PacketAtom.raw sign (PacketLabel.child j α t)) y = 0 := by
    have hmem : PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
        (PacketFormula.transition sign j α terms.toList).atoms := by
      refine (mem_transition_atoms sign j α terms.toList _).2 (Or.inr ?_)
      exact ⟨t, Finset.mem_toList.mpr ht, Or.inr rfl⟩
    obtain ⟨r, _, hWsub, heq⟩ := hreps _ hmem
    rw [heq hy]
    change Complex.exp ((-(t : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) y)) *
      (C.raw sign (PacketLabel.child j α t)).value r y = 0
    rw [C.absent_raw sign j α t (hmiss t ht hnot) r y (hWsub hy)]
    exact mul_zero _
  have hsum : ∑ t ∈ terms,
        Complex.exp ((-(t : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) y)) *
          v (PacketAtom.raw sign (PacketLabel.child j α t)) y =
      ∑ t ∈ terms',
        Complex.exp ((-(t : ℂ)) * Complex.exp (v' (PacketAtom.logarithm sign j j) y)) *
          v' (PacketAtom.raw sign (PacketLabel.child j α t)) y := by
    rw [← Finset.sum_subset hsub fun t ht hnot => hzero t ht hnot]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ∈ terms := hsub ht
    have hlogMem : PacketAtom.logarithm (C := C) sign j j ∈
        (PacketFormula.transition sign j α terms.toList).atoms := by
      refine (mem_transition_atoms sign j α terms.toList _).2 (Or.inr ?_)
      exact ⟨t, Finset.mem_toList.mpr ht', Or.inl rfl⟩
    have hlogMem' : PacketAtom.logarithm (C := C) sign j j ∈
        (PacketFormula.transition sign j α terms'.toList).atoms := by
      refine (mem_transition_atoms sign j α terms'.toList _).2 (Or.inr ?_)
      exact ⟨t, Finset.mem_toList.mpr ht, Or.inl rfl⟩
    have hchildMem : PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
        (PacketFormula.transition sign j α terms.toList).atoms := by
      refine (mem_transition_atoms sign j α terms.toList _).2 (Or.inr ?_)
      exact ⟨t, Finset.mem_toList.mpr ht', Or.inr rfl⟩
    have hchildMem' : PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
        (PacketFormula.transition sign j α terms'.toList).atoms := by
      refine (mem_transition_atoms sign j α terms'.toList _).2 (Or.inr ?_)
      exact ⟨t, Finset.mem_toList.mpr ht, Or.inr rfl⟩
    have hlog := hagree hlogMem hlogMem' ⟨hy, hy'⟩
    have hchild := hagree hchildMem hchildMem' ⟨hy, hy'⟩
    rw [hlog, hchild]
  rw [hparent, hsum]

/-- On one core, children kept only by the other prefix are absent, so every
transition jet of the union equals the jet of this prefix. The children this
prefix keeps still differentiate their exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_jet_eq_left
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C1 : PacketCore Tag F n b} {T2 : PacketTree m n b}
    (E : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation T2 sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ transitionFormulaDomain E sign j α (P1.terms ∪ P2.terms)) :
    (transitionFormulaEvaluation E sign j α (P1.terms ∪ P2.terms)).jet word z =
      (transitionFormulaEvaluation E sign j α P1.terms).jet word z := by
  exact transitionFormula_jet_drop_absent E sign j α (P1.terms ∪ P2.terms) P1.terms
    Finset.subset_union_left
    (fun a ha hnot => not_mem_left_children P1 P2 hcut ha hnot) word hz

/-- On one core, children kept only by the other prefix are absent, so every
transition jet of the union equals the jet of this prefix. The children this
prefix keeps still differentiate their exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_jet_eq_right
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {T1 : PacketTree m n b} {C2 : PacketCore Tag F n b}
    (E : PacketEvaluation C2 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ transitionFormulaDomain E sign j α (P1.terms ∪ P2.terms)) :
    (transitionFormulaEvaluation E sign j α (P1.terms ∪ P2.terms)).jet word z =
      (transitionFormulaEvaluation E sign j α P2.terms).jet word z := by
  exact transitionFormula_jet_drop_absent E sign j α (P1.terms ∪ P2.terms) P2.terms
    Finset.subset_union_right
    (fun a ha hnot => not_mem_right_children P1 P2 hcut ha hnot) word hz

/-- The transition remainder on the common-cutoff union is the sum of the two
prefix remainders. A child kept by only one tree is absent from the other, so
its raw value there is zero. The missing child still has to lie in that
evaluation's domain. Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_remainder_add
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff) {z : ℂ}
    (hz : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩)
    (hz2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      z ∈ E.domain sign (PacketLabel.child j α a) ∧
        z ∈ E1.domain sign (PacketLabel.child j α a) ∧
          z ∈ E2.domain sign (PacketLabel.child j α a))
    (hliftC1 : ∀ a ∈ P1.terms ∪ P2.terms,
      (E1.raw sign (PacketLabel.child j α a)).lift =
        (E.raw sign (PacketLabel.child j α a)).lift)
    (hliftC2 : ∀ a ∈ P1.terms ∪ P2.terms,
      (E2.raw sign (PacketLabel.child j α a)).lift =
        (E.raw sign (PacketLabel.child j α a)).lift) :
    E.transitionRemainder sign j α (sumPrefixTruncation P1 P2 hcut).terms z =
      E1.transitionRemainder sign j α P1.terms z +
        E2.transitionRemainder sign j α P2.terms z := by
  have hterms : (sumPrefixTruncation P1 P2 hcut).terms = P1.terms ∪ P2.terms := rfl
  simp only [PacketEvaluation.transitionRemainder, PacketEvaluation.rawValue, hterms]
  have hparent := sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign
    ⟨j.castSucc, α⟩ hz hz1 hz2 hlift1 hlift2 []
  have hzero1 : ∀ a ∈ P1.terms ∪ P2.terms, a ∉ P1.terms →
      (E1.raw sign (PacketLabel.child j α a)).jet [] z = 0 := by
    intro a ha hnot
    exact packetEvaluation_absentChild_jet E1 sign j α a
      (not_mem_left_children P1 P2 hcut ha hnot) (hchild a ha).2.1
  have hzero2 : ∀ a ∈ P1.terms ∪ P2.terms, a ∉ P2.terms →
      (E2.raw sign (PacketLabel.child j α a)).jet [] z = 0 := by
    intro a ha hnot
    exact packetEvaluation_absentChild_jet E2 sign j α a
      (not_mem_right_children P1 P2 hcut ha hnot) (hchild a ha).2.2
  have hsum1 :
      ∑ a ∈ P1.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E1.raw sign (PacketLabel.child j α a)).jet [] z =
      ∑ a ∈ P1.terms ∪ P2.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E1.raw sign (PacketLabel.child j α a)).jet [] z :=
    Finset.sum_subset Finset.subset_union_left fun a ha hnot => by
      rw [hzero1 a ha hnot, mul_zero]
  have hsum2 :
      ∑ a ∈ P2.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E2.raw sign (PacketLabel.child j α a)).jet [] z =
      ∑ a ∈ P1.terms ∪ P2.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E2.raw sign (PacketLabel.child j α a)).jet [] z :=
    Finset.sum_subset Finset.subset_union_right fun a ha hnot => by
      rw [hzero2 a ha hnot, mul_zero]
  have hchildJet :
      ∑ a ∈ P1.terms ∪ P2.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E.raw sign (PacketLabel.child j α a)).jet [] z =
      ∑ a ∈ P1.terms ∪ P2.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E1.raw sign (PacketLabel.child j α a)).jet [] z +
      ∑ a ∈ P1.terms ∪ P2.terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E2.raw sign (PacketLabel.child j α a)).jet [] z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hzE, hzE1, hzE2⟩ := hchild a ha
    have hadd := sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign
      (PacketLabel.child j α a) hzE hzE1 hzE2 (hliftC1 a ha) (hliftC2 a ha) []
    rw [hadd, mul_add]
  rw [hparent, hchildJet, ← hsum1, ← hsum2]
  ring

/-- Atomwise agreement on an open set passes to the formula. A derivative
agrees because the two evaluations are equal on a neighborhood of each point.
Source: `04-calculus.tex:101–109`. -/
private theorem formula_eval_eqOn {C : PacketCore Tag F n b}
    (f : PacketFormula C)
    {v v' : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (h : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W) :
    EqOn (f.eval v) (f.eval v') W := by
  induction f with
  | constant _ =>
    intro _ _
    rfl
  | coordinate _ =>
    intro _ _
    rfl
  | atom a =>
    intro _ hy
    exact h a (List.mem_singleton.mpr rfl) hy
  | add f g ihf ihg =>
    intro y hy
    have hf : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, EqOn (v a) (v' a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    change f.eval v y + g.eval v y = f.eval v' y + g.eval v' y
    rw [ihf hf hy, ihg hg hy]
  | mul f g ihf ihg =>
    intro y hy
    have hf : ∀ a ∈ f.atoms, EqOn (v a) (v' a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inl ha))
    have hg : ∀ a ∈ g.atoms, EqOn (v a) (v' a) W :=
      fun a ha => h a (by simpa [PacketFormula.atoms] using List.mem_append.mpr (Or.inr ha))
    change f.eval v y * g.eval v y = f.eval v' y * g.eval v' y
    rw [ihf hf hy, ihg hg hy]
  | inv f ih =>
    intro y hy
    change (f.eval v y)⁻¹ = (f.eval v' y)⁻¹
    rw [ih h hy]
  | exp f ih =>
    intro y hy
    change Complex.exp (f.eval v y) = Complex.exp (f.eval v' y)
    rw [ih h hy]
  | differentiate slot f ih =>
    intro y hy
    change complexIndependentJet [slot] (f.eval v) y =
      complexIndependentJet [slot] (f.eval v') y
    have hnear : f.eval v =ᶠ[𝓝 y] f.eval v' := by
      filter_upwards [hW.mem_nhds hy] with _ hx
      exact ih h hx
    exact (complexIndependentJet_eventuallyEq hnear [slot]).self_of_nhds

/-- Two evaluations of one formula have the same jets. Each local formula
uses representatives of the evaluation's own tag, and those representatives
agree on the overlap. Source: `04-calculus.tex:101–109`. -/
theorem formulaEvaluation_jet_agree
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (Φ Ψ : FormulaEvaluation E f D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    Φ.jet word z = Ψ.jet word z := by
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  obtain ⟨W', v', hW', hWz', hreps', _, hjet'⟩ := Ψ.local_formula z hz
  have hatom : ∀ a ∈ f.atoms, EqOn (v a) (v' a) (W ∩ W') := by
    intro a ha y hy
    obtain ⟨r, htag, hWsub, heq⟩ := hreps a ha
    obtain ⟨r', htag', hWsub', heq'⟩ := hreps' a ha
    have hval := a.function.overlap r r' (htag.trans htag'.symm)
      ⟨hWsub hy.1, hWsub' hy.2⟩
    exact (heq hy.1).trans (hval.trans (heq' hy.2).symm)
  have hfun : f.eval v =ᶠ[𝓝 (T.input z)] f.eval v' := by
    filter_upwards [hW.mem_nhds hWz, hW'.mem_nhds hWz'] with y hy hy'
    exact formula_eval_eqOn f (hW.inter hW') hatom ⟨hy, hy'⟩
  rw [hjet word, hjet' word, (complexIndependentJet_eventuallyEq hfun word).self_of_nhds]

/-- A formula evaluation on a smaller set keeps the same jets.
Source: `04-calculus.tex:101–109`. -/
def formulaEvaluation_restrict
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (Φ : FormulaEvaluation E f D) {D' : Set ℂ} (hsub : D' ⊆ D) :
    FormulaEvaluation E f D' where
  atom_domains := fun a ha => hsub.trans (Φ.atom_domains a ha)
  jet := Φ.jet
  local_formula := fun z hz => Φ.local_formula z (hsub hz)

theorem formulaEvaluation_restrict_jet
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (Φ : FormulaEvaluation E f D) {D' : Set ℂ} (hsub : D' ⊆ D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (_hz : z ∈ D') :
    (formulaEvaluation_restrict Φ hsub).jet word z = Φ.jet word z := rfl

/-- The transition formula on any subset of its constructed domain.
The fringe is such a subset once it sits in that domain.
Source: `04-calculus.tex:101–127,291–312`. -/
def transitionFormulaEvaluation_restrict
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ) {D : Set ℂ}
    (hsub : D ⊆ transitionFormulaDomain E sign j α terms) :
    FormulaEvaluation E (PacketFormula.transition sign j α terms.toList) D :=
  formulaEvaluation_restrict (transitionFormulaEvaluation E sign j α terms) hsub

theorem transitionFormulaEvaluation_restrict_jet_eq_remainder
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ) {D : Set ℂ}
    (hsub : D ⊆ transitionFormulaDomain E sign j α terms) {z : ℂ} (hz : z ∈ D)
    (hroom : z ∈ (T.geometry.room sign j).domain) :
    (transitionFormulaEvaluation_restrict E sign j α terms hsub).jet [] z =
      E.transitionRemainder sign j α terms z :=
  transitionFormula_jet_eq_remainder E sign j α terms
    (transitionFormulaEvaluation_restrict E sign j α terms hsub) hz hroom

/-- The band fringe lies in the transition-formula domain once the parent and
every retained child are evaluated on that fringe. The fringe already lies in
the room. Source: `04-calculus.tex:101–127,291–312`. -/
theorem fringe_subset_transitionFormulaDomain
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a)) :
    (T.geometry.room sign j).fringe ⊆ transitionFormulaDomain E sign j α terms := by
  intro z hz
  exact ⟨⟨hz.1, hparent hz⟩, fun a ha => hchild a ha hz⟩

/-- The transition formula on the fringe. The domain is the fringe. A bound on
a nonzero word is not part of this record.
Source: `04-calculus.tex:101–127,291–312`. -/
def transitionFormulaEvaluation_on_fringe
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a)) :
    FormulaEvaluation E (PacketFormula.transition sign j α terms.toList)
      (T.geometry.room sign j).fringe :=
  transitionFormulaEvaluation_restrict E sign j α terms
    (fringe_subset_transitionFormulaDomain E sign j α terms hparent hchild)

/-- The empty jet on that fringe is still the scalar remainder.
Source: `04-calculus.tex:101–127`. -/
theorem transitionFormulaEvaluation_on_fringe_jet_eq_remainder
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe) :
    (transitionFormulaEvaluation_on_fringe E sign j α terms hparent hchild).jet [] z =
      E.transitionRemainder sign j α terms z :=
  transitionFormulaEvaluation_restrict_jet_eq_remainder E sign j α terms
    (fringe_subset_transitionFormulaDomain E sign j α terms hparent hchild) hz hz.1

/-- The fringe record keeps the jets of the transition formula on the full
constructed domain. Source: `04-calculus.tex:101–127`. -/
theorem transitionFormulaEvaluation_on_fringe_jet
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) :
    (transitionFormulaEvaluation_on_fringe E sign j α terms hparent hchild).jet word z =
      (transitionFormulaEvaluation E sign j α terms).jet word z := by
  unfold transitionFormulaEvaluation_on_fringe transitionFormulaEvaluation_restrict
  exact formulaEvaluation_restrict_jet
    (transitionFormulaEvaluation E sign j α terms)
    (fringe_subset_transitionFormulaDomain E sign j α terms hparent hchild) word hz

private theorem backgroundTransition_term_atoms {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (a : ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a) := by
  simp [PacketFormula.atoms]

private theorem mem_backgroundTransition_atoms {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms ↔
      c = PacketAtom.background sign j l ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (backgroundTransition_term_atoms l sign j t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (backgroundTransition_term_atoms l sign j t c).2 hc⟩

private theorem backgroundTransition_regular {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).RegularAt v x := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.RegularAt]
  refine ⟨trivial, trivial, ?_⟩
  refine formula_sum_regular _ v ?_ x
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  simp [PacketFormula.RegularAt]

private theorem backgroundTransition_eval {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (PacketAtom.background sign j l) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)) x)) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg (fun t => v (PacketAtom.background sign j l) x + (-1 : ℂ) * t) ?_
  rw [formula_sum_eval]
  simp only [List.map_map]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a _
  simp [PacketFormula.eval]

private theorem backgroundTransition_jet_crossCore
    {C C' : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (v' : PacketAtom C' → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hparent : EqOn (v (PacketAtom.background sign j l))
      (v' (PacketAtom.background sign j l)) W)
    (hlog : ∀ a ∈ terms, EqOn (v (PacketAtom.logarithm sign j j))
      (v' (PacketAtom.logarithm sign j j)) W)
    (hchild : ∀ a ∈ terms, EqOn
      (v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)))
      (v' (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a))) W)
    (word : List (ComplexDerivativeSlot (n + k)))
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    complexIndependentJet word
        ((PacketFormula.backgroundTransition l sign j terms).eval v) y =
      complexIndependentJet word
        ((PacketFormula.backgroundTransition (C := C') l sign j terms).eval v') y := by
  have hfun : EqOn ((PacketFormula.backgroundTransition l sign j terms).eval v)
      ((PacketFormula.backgroundTransition (C := C') l sign j terms).eval v') W := by
    intro x hx
    rw [backgroundTransition_eval l sign j terms v x,
      backgroundTransition_eval l sign j terms v' x, hparent hx]
    refine congrArg (fun t => v' (PacketAtom.background sign j l) x + t) ?_
    refine congrArg (fun t => (-1 : ℂ) * t) ?_
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro a ha
    rw [hlog a ha hx, hchild a ha hx]
  have hnear : (PacketFormula.backgroundTransition l sign j terms).eval v =ᶠ[𝓝 y]
      (PacketFormula.backgroundTransition (C := C') l sign j terms).eval v' := by
    filter_upwards [hW.mem_nhds hy] with x hx
    exact hfun hx
  exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds

/-- Points where the current background, its logarithm, and every retained
zero-child background raw are on the evaluation.
Source: `04-calculus.tex:101–127,141–158`. -/
def backgroundTransitionFormulaDomain
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) : Set ℂ :=
  (T.geometry.room sign j).domain ∩
    {z | ∀ a ∈ terms, z ∈ E.backgroundRawDomain l sign (PacketLabel.child j 0 a)}

/-- Local representatives of the background, the current logarithm, and the
retained zero-child background raws determine every independent jet of the
background-transition formula. A nonzero word differentiates the exponential
weights. Source: `04-calculus.tex:101–127,141–158`. -/
def backgroundTransitionFormulaEvaluation
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) :
    FormulaEvaluation E (PacketFormula.backgroundTransition l sign j terms.toList)
      (backgroundTransitionFormulaDomain E l sign j terms) := by
  classical
  let atomValue : ℂ → PacketAtom C → ComplexSpace (n + k) → ℂ := fun z a x =>
    if hza : z ∈ a.domain E then
      a.function.value (chosenAtomRep E a z hza) x
    else
      0
  let formulaJet : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ := fun word z =>
    if hz : z ∈ backgroundTransitionFormulaDomain E l sign j terms then
      complexIndependentJet word
        ((PacketFormula.backgroundTransition l sign j terms.toList).eval (atomValue z))
        (T.input z)
    else
      0
  refine {
    atom_domains := ?_
    jet := formulaJet
    local_formula := ?_ }
  · intro a ha z hz
    rcases (mem_backgroundTransition_atoms l sign j terms.toList a).1 ha with hc | ⟨t, ht, hc⟩
    · subst hc
      simpa [PacketAtom.domain] using hz.1
    · rcases hc with hc | hc
      · subst hc
        simpa [PacketAtom.domain] using hz.1
      · subst hc
        simpa [PacketAtom.domain] using hz.2 t (Finset.mem_toList.mp ht)
  · intro z hz
    have hB : z ∈ (PacketAtom.background sign j l).domain E := hz.1
    have hL : z ∈ (PacketAtom.logarithm sign j j).domain E := hz.1
    have hC : ∀ a, a ∈ terms →
        z ∈ (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)).domain E :=
      fun a ha => hz.2 a ha
    let childDom : {a : ℝ // a ∈ terms} → Set (ComplexSpace (n + k)) := fun a =>
      (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a.1)).function.domain
        (chosenAtomRep E (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a.1)) z
          (hC a.1 a.2))
    let W : Set (ComplexSpace (n + k)) :=
      (PacketAtom.background sign j l).function.domain
          (chosenAtomRep E (PacketAtom.background sign j l) z hB) ∩
        (PacketAtom.logarithm sign j j).function.domain
          (chosenAtomRep E (PacketAtom.logarithm sign j j) z hL) ∩
        ⋂ a ∈ terms.attach, childDom a
    let v := atomValue z
    refine ⟨W, v, ?_, ?_, ?_, ?_, ?_⟩
    · refine (IsOpen.inter ?_ ?_).inter ?_
      · exact (PacketAtom.background sign j l).function.domain_open _
      · exact (PacketAtom.logarithm sign j j).function.domain_open _
      · exact isOpen_biInter_finset fun a _ =>
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a.1)).function.domain_open
            (chosenAtomRep E (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a.1)) z
              (hC a.1 a.2))
    · refine ⟨⟨(chosenAtomRep_spec E _ z hB).1, (chosenAtomRep_spec E _ z hL).1⟩, ?_⟩
      refine mem_biInter ?_
      intro a _
      exact (chosenAtomRep_spec E _ z (hC a.1 a.2)).1
    · intro atom hatom
      rcases (mem_backgroundTransition_atoms l sign j terms.toList atom).1 hatom with
        hc | ⟨t, ht, hc⟩
      · subst hc
        refine ⟨chosenAtomRep E (PacketAtom.background sign j l) z hB,
          (chosenAtomRep_spec E (PacketAtom.background sign j l) z hB).2, ?_, ?_⟩
        · intro x hx
          exact hx.1.1
        · intro x _
          unfold v atomValue
          rw [dite_eq_left hB]
      · rcases hc with hc | hc
        · subst hc
          refine ⟨chosenAtomRep E (PacketAtom.logarithm sign j j) z hL,
            (chosenAtomRep_spec E (PacketAtom.logarithm sign j j) z hL).2, ?_, ?_⟩
          · intro x hx
            exact hx.1.2
          · intro x _
            unfold v atomValue
            rw [dite_eq_left hL]
        · subst hc
          have ht' : t ∈ terms := Finset.mem_toList.mp ht
          refine ⟨chosenAtomRep E
              (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t)) z (hC t ht'),
            (chosenAtomRep_spec E
              (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t)) z (hC t ht')).2,
            ?_, ?_⟩
          · intro x hx
            exact biInter_subset_of_mem (Finset.mem_attach terms ⟨t, ht'⟩) hx.2
          · intro x _
            unfold v atomValue
            rw [dite_eq_left (hC t ht')]
    · intro x _
      exact backgroundTransition_regular l sign j terms.toList v x
    · intro word
      unfold formulaJet
      rw [dite_eq_left hz]

/-- The empty jet of a background transition is the background minus the
weighted zero-child background raws. The weight is the current band scale.
Source: `04-calculus.tex:101–127,141–158`. -/
theorem backgroundTransitionFormula_jet_eq
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) {D : Set ℂ}
    (Φ : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j terms.toList) D)
    {z : ℂ} (hz : z ∈ D) (hroom : z ∈ (T.geometry.room sign j).domain) :
    Φ.jet [] z =
      (E.background sign j l).jet [] z - ∑ a ∈ terms,
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
          (E.backgroundRaw l sign (PacketLabel.child j 0 a)).jet [] z := by
  obtain ⟨_W, v, _, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  have hpoint : Φ.jet [] z =
      (PacketFormula.backgroundTransition l sign j terms.toList).eval v (T.input z) := by
    simpa [complexIndependentJet] using hjet []
  have hval : ∀ a ∈ (PacketFormula.backgroundTransition l sign j terms.toList).atoms,
      v a (T.input z) = (a.evaluation E).jet [] z := by
    intro a ha
    obtain ⟨r, htag, hsub, heq⟩ := hreps a ha
    have hin : T.input z ∈ a.function.domain r := hsub hWz
    have hv : v a (T.input z) = a.function.value r (T.input z) := heq hWz
    have hrep : (a.evaluation E).jet [] z = a.function.value r (T.input z) := by
      simpa [complexIndependentJet] using
        evaluation_jet_at_representative (a.evaluation E) (Φ.atom_domains a ha hz)
          ⟨r, hin, htag⟩ []
    exact hv.trans hrep.symm
  rw [hpoint, backgroundTransition_eval]
  have hparent : v (PacketAtom.background sign j l) (T.input z) =
      (E.background sign j l).jet [] z := by
    have hv := hval _
      ((mem_backgroundTransition_atoms l sign j terms.toList _).2 (Or.inl rfl))
    simpa [PacketAtom.evaluation] using hv
  rw [hparent, Finset.sum_map_toList, neg_one_mul, sub_eq_add_neg]
  refine congrArg (fun t => (E.background sign j l).jet [] z + -t) ?_
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hmem : a ∈ terms.toList := Finset.mem_toList.mpr ha
  have hvlog := hval (PacketAtom.logarithm sign j j)
    ((mem_backgroundTransition_atoms l sign j terms.toList _).2
      (Or.inr ⟨a, hmem, Or.inl rfl⟩))
  have hvchild := hval (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a))
    ((mem_backgroundTransition_atoms l sign j terms.toList _).2
      (Or.inr ⟨a, hmem, Or.inr rfl⟩))
  dsimp only [PacketAtom.evaluation] at hvlog hvchild
  rw [hvlog, hvchild, E.logarithm_identity sign j j z hroom]
  simp [BandDetermination.scale]

/-- The empty background-transition jet of the sum is the first summand's.
Backgrounds and background-raw jets copy. The scale weight is the test's.
Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_backgroundTransition_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j terms.toList) D)
    (Φ1 : FormulaEvaluation E1
      (PacketFormula.backgroundTransition l sign j terms.toList) D1)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1)
    (hroom : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftChild : ∀ a ∈ terms,
      (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
        (E1.backgroundRaw l sign (PacketLabel.child j 0 a)).lift) :
    Φ.jet [] z = Φ1.jet [] z := by
  rw [backgroundTransitionFormula_jet_eq E l sign j terms Φ hz hroom,
    backgroundTransitionFormula_jet_eq E1 l sign j terms Φ1 hz1 hroom]
  have hparent := sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign j l
    hroom hliftj []
  rw [hparent]
  refine congrArg (fun t => (E1.background sign j l).jet [] z - t) ?_
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hmem : a ∈ terms.toList := Finset.mem_toList.mpr ha
  have hzE : z ∈ E.backgroundRawDomain l sign (PacketLabel.child j 0 a) := by
    simpa [PacketAtom.domain] using
      Φ.atom_domains _
        ((mem_backgroundTransition_atoms l sign j terms.toList _).2
          (Or.inr ⟨a, hmem, Or.inr rfl⟩)) hz
  have hzE1 : z ∈ E1.backgroundRawDomain l sign (PacketLabel.child j 0 a) := by
    simpa [PacketAtom.domain] using
      Φ1.atom_domains _
        ((mem_backgroundTransition_atoms l sign j terms.toList _).2
          (Or.inr ⟨a, hmem, Or.inr rfl⟩)) hz1
  have hchild := sameLift_jet_eq
    (E.backgroundRaw l sign (PacketLabel.child j 0 a))
    (E1.backgroundRaw l sign (PacketLabel.child j 0 a)) hzE hzE1
    (hliftChild a ha) []
  rw [hchild]

/-- Every background-transition jet of the sum equals the first summand's.
The background, the logarithm, and each retained child agree on a
neighborhood once their lifts agree, so the differentiated weights agree.
Source: `04-calculus.tex:101–127,141–158,184–205`. -/
theorem sumPacketCore_backgroundTransition_jet_word
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j terms.toList) D)
    (Φ1 : FormulaEvaluation E1
      (PacketFormula.backgroundTransition l sign j terms.toList) D1)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftChild : ∀ a ∈ terms,
      (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
        (E1.backgroundRaw l sign (PacketLabel.child j 0 a)).lift)
    (word : List (ComplexDerivativeSlot (n + k))) :
    Φ.jet word z = Φ1.jet word z := by
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  obtain ⟨W1, v1, hW1, hWz1, hreps1, _, hjet1⟩ := Φ1.local_formula z hz1
  rw [hjet word, hjet1 word]
  refine backgroundTransition_jet_crossCore l sign j terms.toList v v1
    (hW.inter hW1) ?_ ?_ ?_ word ⟨hWz, hWz1⟩
  · intro x hx
    have hmem : PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l ∈
        (PacketFormula.backgroundTransition (C := sumPacketCore C1 C2 hfree hlift)
          l sign j terms.toList).atoms :=
      (mem_backgroundTransition_atoms l sign j terms.toList _).2 (Or.inl rfl)
    have hmem1 : PacketAtom.background (C := C1) sign j l ∈
        (PacketFormula.backgroundTransition (C := C1) l sign j terms.toList).atoms :=
      (mem_backgroundTransition_atoms l sign j terms.toList _).2 (Or.inl rfl)
    obtain ⟨r, htag, hsub, heq⟩ := hreps _ hmem
    obtain ⟨r1, htag1, hsub1, heq1⟩ := hreps1 _ hmem1
    have htags :
        (PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l).function.tag r =
          (PacketAtom.background (C := C1) sign j l).function.tag r1 := by
      have hleft :
          (PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l).function.tag r =
            E.lift sign j := by
        have htag' :
            (PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l).function.tag r =
              (E.background sign j l).lift := by
          simpa [PacketAtom.evaluation] using htag
        exact htag'.trans (E.background_lift sign j l)
      have hright :
          (PacketAtom.background (C := C1) sign j l).function.tag r1 = E1.lift sign j := by
        have htag' :
            (PacketAtom.background (C := C1) sign j l).function.tag r1 =
              (E1.background sign j l).lift := by
          simpa [PacketAtom.evaluation] using htag1
        exact htag'.trans (E1.background_lift sign j l)
      exact hleft.trans (hliftj.trans hright.symm)
    have hval :=
      (PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l).function.overlap
        r r1 htags ⟨hsub hx.1, hsub1 hx.2⟩
    exact (heq hx.1).trans (hval.trans (heq1 hx.2).symm)
  · intro a ha x hx
    have hmem : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j ∈
        (PacketFormula.backgroundTransition (C := sumPacketCore C1 C2 hfree hlift)
          l sign j terms.toList).atoms :=
      (mem_backgroundTransition_atoms l sign j terms.toList _).2
        (Or.inr ⟨a, ha, Or.inl rfl⟩)
    have hmem1 : PacketAtom.logarithm (C := C1) sign j j ∈
        (PacketFormula.backgroundTransition (C := C1) l sign j terms.toList).atoms :=
      (mem_backgroundTransition_atoms l sign j terms.toList _).2
        (Or.inr ⟨a, ha, Or.inl rfl⟩)
    obtain ⟨r, htag, hsub, heq⟩ := hreps _ hmem
    obtain ⟨r1, htag1, hsub1, heq1⟩ := hreps1 _ hmem1
    have htags :
        (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j).function.tag r =
          (PacketAtom.logarithm (C := C1) sign j j).function.tag r1 := by
      have hleft :
          (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j).function.tag r =
            E.lift sign j := by
        have htag' :
            (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j).function.tag r =
              (E.logarithm sign j j).lift := by
          simpa [PacketAtom.evaluation] using htag
        exact htag'.trans (E.logarithm_lift sign j j)
      have hright :
          (PacketAtom.logarithm (C := C1) sign j j).function.tag r1 = E1.lift sign j := by
        have htag' :
            (PacketAtom.logarithm (C := C1) sign j j).function.tag r1 =
              (E1.logarithm sign j j).lift := by
          simpa [PacketAtom.evaluation] using htag1
        exact htag'.trans (E1.logarithm_lift sign j j)
      exact hleft.trans (hliftj.trans hright.symm)
    have hval :=
      (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j j).function.overlap
        r r1 htags ⟨hsub hx.1, hsub1 hx.2⟩
    exact (heq hx.1).trans (hval.trans (heq1 hx.2).symm)
  · intro a ha x hx
    have hfin : a ∈ terms := Finset.mem_toList.mp ha
    have hmem : PacketAtom.backgroundRaw (C := sumPacketCore C1 C2 hfree hlift) l sign
          (PacketLabel.child j 0 a) ∈
        (PacketFormula.backgroundTransition (C := sumPacketCore C1 C2 hfree hlift)
          l sign j terms.toList).atoms :=
      (mem_backgroundTransition_atoms l sign j terms.toList _).2
        (Or.inr ⟨a, ha, Or.inr rfl⟩)
    have hmem1 : PacketAtom.backgroundRaw (C := C1) l sign (PacketLabel.child j 0 a) ∈
        (PacketFormula.backgroundTransition (C := C1) l sign j terms.toList).atoms :=
      (mem_backgroundTransition_atoms l sign j terms.toList _).2
        (Or.inr ⟨a, ha, Or.inr rfl⟩)
    obtain ⟨r, htag, hsub, heq⟩ := hreps _ hmem
    obtain ⟨r1, htag1, hsub1, heq1⟩ := hreps1 _ hmem1
    have htags :
        (PacketAtom.backgroundRaw (C := sumPacketCore C1 C2 hfree hlift) l sign
          (PacketLabel.child j 0 a)).function.tag r =
          (PacketAtom.backgroundRaw (C := C1) l sign (PacketLabel.child j 0 a)).function.tag r1 := by
      have hleft :
          (PacketAtom.backgroundRaw (C := sumPacketCore C1 C2 hfree hlift) l sign
            (PacketLabel.child j 0 a)).function.tag r =
            (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift := by
        simpa [PacketAtom.evaluation] using htag
      have hright :
          (PacketAtom.backgroundRaw (C := C1) l sign (PacketLabel.child j 0 a)).function.tag r1 =
            (E1.backgroundRaw l sign (PacketLabel.child j 0 a)).lift := by
        simpa [PacketAtom.evaluation] using htag1
      exact hleft.trans ((hliftChild a hfin).trans hright.symm)
    have hval :=
      (PacketAtom.backgroundRaw (C := sumPacketCore C1 C2 hfree hlift) l sign
        (PacketLabel.child j 0 a)).function.overlap r r1 htags ⟨hsub hx.1, hsub1 hx.2⟩
    exact (heq hx.1).trans (hval.trans (heq1 hx.2).symm)

private theorem packetLabel_child_castSucc {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : j.val + 1 < m) :
    PacketLabel.child j α a =
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, Fin.snoc α a⟩ : PacketLabel m) := by
  apply Sigma.ext
  · apply Fin.ext
    simp [PacketLabel.child, Fin.castSucc]
  · simp [PacketLabel.child, Fin.castSucc, Fin.val_mk]

/-- A zero-prefix child of a non-final band is that next band's label, so its
background-raw lift is the next band lift. A child of the last band is a leaf
label. Source: `04-calculus.tex:141–158`. -/
theorem backgroundRaw_child_lift
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m) (a : ℝ)
    (h : j.val + 1 < m) :
    (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
      E.lift sign ⟨j.val + 1, h⟩ := by
  rw [packetLabel_child_castSucc j (0 : Space j.val) a h]
  exact E.backgroundRaw_lift l sign ⟨j.val + 1, h⟩ (Fin.snoc (0 : Space j.val) a)

/-- On a non-final band, equal next-band lifts identify every zero-prefix
child background-raw lift. Source: `04-calculus.tex:141–158,184–205`. -/
theorem backgroundRaw_child_lift_of_next
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C C1 : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (E1 : PacketEvaluation C1 T)
    (l : Fin m) (sign : Bool) (j : Fin m) (a : ℝ)
    (h : j.val + 1 < m)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩) :
    (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
      (E1.backgroundRaw l sign (PacketLabel.child j 0 a)).lift := by
  rw [backgroundRaw_child_lift E l sign j a h,
    backgroundRaw_child_lift E1 l sign j a h, hliftNext]

/-- The sum keeps the first background atlas, so each of its truncations is
already a truncation of the sum. The second background tree is not joined.
Source: `04-calculus.tex:141–158,184–205,291–312`. -/
def sumPacketCore_backgroundTruncation
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P : PrefixTruncation (C1.backgroundAtlas l).tree sign j α M) :
    PrefixTruncation ((sumPacketCore C1 C2 hfree hlift).backgroundAtlas l).tree
      sign j α M :=
  P

/-- The band fringe lies in the background-transition domain once every
retained zero-child background raw is evaluated on that fringe. The fringe
already lies in the room, which carries the background and the logarithm.
Source: `04-calculus.tex:141–158,291–312`. -/
theorem fringe_subset_backgroundTransitionFormulaDomain
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ)
    (hchild : ∀ a ∈ terms, (T.geometry.room sign j).fringe ⊆
      E.backgroundRawDomain l sign (PacketLabel.child j 0 a)) :
    (T.geometry.room sign j).fringe ⊆
      backgroundTransitionFormulaDomain E l sign j terms := by
  intro z hz
  exact ⟨hz.1, fun a ha => hchild a ha hz⟩

/-- The background-transition formula on the fringe. A bound on a nonzero
word is not part of this record. Source: `04-calculus.tex:141–158,291–312`. -/
def backgroundTransitionFormulaEvaluation_on_fringe
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ)
    (hchild : ∀ a ∈ terms, (T.geometry.room sign j).fringe ⊆
      E.backgroundRawDomain l sign (PacketLabel.child j 0 a)) :
    FormulaEvaluation E (PacketFormula.backgroundTransition l sign j terms.toList)
      (T.geometry.room sign j).fringe :=
  formulaEvaluation_restrict (backgroundTransitionFormulaEvaluation E l sign j terms)
    (fringe_subset_backgroundTransitionFormulaDomain E l sign j terms hchild)

/-- On one input, every transition jet of the common-cutoff union, read on the
fringe, equals the jet of that input's own prefix. The prefix's children still
differentiate their exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_jet_eq_left
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C1 : PacketCore Tag F n b} {T2 : PacketTree m n b}
    (E : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation T2 sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) :
    (transitionFormulaEvaluation_on_fringe E sign j α (P1.terms ∪ P2.terms)
        hparent hchild).jet word z =
      (transitionFormulaEvaluation E sign j α P1.terms).jet word z := by
  unfold transitionFormulaEvaluation_on_fringe transitionFormulaEvaluation_restrict
  rw [formulaEvaluation_restrict_jet
      (transitionFormulaEvaluation E sign j α (P1.terms ∪ P2.terms))
      (fringe_subset_transitionFormulaDomain E sign j α (P1.terms ∪ P2.terms)
        hparent hchild) word hz,
    sumPrefixTransition_jet_eq_left E sign j α M P1 P2 hcut word
      ((fringe_subset_transitionFormulaDomain E sign j α (P1.terms ∪ P2.terms)
        hparent hchild) hz)]

/-- On one input, every transition jet of the common-cutoff union, read on the
fringe, equals the jet of that input's own prefix. The prefix's children still
differentiate their exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_jet_eq_right
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {T1 : PacketTree m n b} {C2 : PacketCore Tag F n b}
    (E : PacketEvaluation C2 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) :
    (transitionFormulaEvaluation_on_fringe E sign j α (P1.terms ∪ P2.terms)
        hparent hchild).jet word z =
      (transitionFormulaEvaluation E sign j α P2.terms).jet word z := by
  unfold transitionFormulaEvaluation_on_fringe transitionFormulaEvaluation_restrict
  rw [formulaEvaluation_restrict_jet
      (transitionFormulaEvaluation E sign j α (P1.terms ∪ P2.terms))
      (fringe_subset_transitionFormulaDomain E sign j α (P1.terms ∪ P2.terms)
        hparent hchild) word hz,
    sumPrefixTransition_jet_eq_right E sign j α M P1 P2 hcut word
      ((fringe_subset_transitionFormulaDomain E sign j α (P1.terms ∪ P2.terms)
        hparent hchild) hz)]

/-- A supplied evaluation of one prefix has the same fringe jets as the
common-cutoff union on that same input. The supplied jets may come from a
uniform transition of the prefix. This does not add the two inputs.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_jet_of_left
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C1 : PacketCore Tag F n b} {T2 : PacketTree m n b}
    (E : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation T2 sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (Φ : FormulaEvaluation E
      (PacketFormula.transition sign j α P1.terms.toList)
      (T.geometry.room sign j).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) :
    (transitionFormulaEvaluation_on_fringe E sign j α (P1.terms ∪ P2.terms)
        hparent hchild).jet word z = Φ.jet word z := by
  have hchild1 : ∀ a ∈ P1.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a) :=
    fun a ha => hchild a (Finset.mem_union.mpr (Or.inl ha))
  rw [sumPrefixTransition_fringe_jet_eq_left E sign j α M P1 P2 hcut hparent hchild word hz,
    ← transitionFormulaEvaluation_on_fringe_jet E sign j α P1.terms hparent hchild1 word hz]
  exact formulaEvaluation_jet_agree
    (transitionFormulaEvaluation_on_fringe E sign j α P1.terms hparent hchild1) Φ word hz

/-- A supplied evaluation of one prefix has the same fringe jets as the
common-cutoff union on that same input. The supplied jets may come from a
uniform transition of the prefix. This does not add the two inputs.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_jet_of_right
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {T1 : PacketTree m n b} {C2 : PacketCore Tag F n b}
    (E : PacketEvaluation C2 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (Φ : FormulaEvaluation E
      (PacketFormula.transition sign j α P2.terms.toList)
      (T.geometry.room sign j).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) :
    (transitionFormulaEvaluation_on_fringe E sign j α (P1.terms ∪ P2.terms)
        hparent hchild).jet word z = Φ.jet word z := by
  have hchild2 : ∀ a ∈ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a) :=
    fun a ha => hchild a (Finset.mem_union.mpr (Or.inr ha))
  rw [sumPrefixTransition_fringe_jet_eq_right E sign j α M P1 P2 hcut hparent hchild word hz,
    ← transitionFormulaEvaluation_on_fringe_jet E sign j α P2.terms hparent hchild2 word hz]
  exact formulaEvaluation_jet_agree
    (transitionFormulaEvaluation_on_fringe E sign j α P2.terms hparent hchild2) Φ word hz

/-- A bound on a supplied prefix evaluation is a bound on the common-cutoff
union, on that same input and at the same fringe point. The two inputs are
not added. Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_norm_of_left
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C1 : PacketCore Tag F n b} {T2 : PacketTree m n b}
    (E : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation T2 sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (Φ : FormulaEvaluation E
      (PacketFormula.transition sign j α P1.terms.toList)
      (T.geometry.room sign j).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) {K B S : ℝ}
    (hΦ : ‖Φ.jet word z‖ ≤ K * Real.exp (-B * S)) :
    ‖(transitionFormulaEvaluation_on_fringe E sign j α (P1.terms ∪ P2.terms)
        hparent hchild).jet word z‖ ≤ K * Real.exp (-B * S) := by
  rw [sumPrefixTransition_fringe_jet_of_left E sign j α M P1 P2 hcut hparent hchild Φ word hz]
  exact hΦ

/-- A bound on a supplied prefix evaluation is a bound on the common-cutoff
union, on that same input and at the same fringe point. The two inputs are
not added. Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_norm_of_right
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {T1 : PacketTree m n b} {C2 : PacketCore Tag F n b}
    (E : PacketEvaluation C2 T) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (Φ : FormulaEvaluation E
      (PacketFormula.transition sign j α P2.terms.toList)
      (T.geometry.room sign j).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) {K B S : ℝ}
    (hΦ : ‖Φ.jet word z‖ ≤ K * Real.exp (-B * S)) :
    ‖(transitionFormulaEvaluation_on_fringe E sign j α (P1.terms ∪ P2.terms)
        hparent hchild).jet word z‖ ≤ K * Real.exp (-B * S) := by
  rw [sumPrefixTransition_fringe_jet_of_right E sign j α M P1 P2 hcut hparent hchild Φ word hz]
  exact hΦ

/-- The common-cutoff transition formula on any subset of the union domain.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
def sumPrefixTransitionFormulaEvaluation_restrict
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff) {D : Set ℂ}
    (hsub : D ⊆ transitionFormulaDomain E sign j α
      (sumPrefixTruncation P1 P2 hcut).terms) :
    FormulaEvaluation E
      (PacketFormula.transition sign j α (sumPrefixTruncation P1 P2 hcut).terms.toList) D :=
  formulaEvaluation_restrict
    (sumPrefixTransitionFormulaEvaluation C1 C2 hfree hlift E sign j α M P1 P2 hcut) hsub

/-- The empty jet of the restricted union formula is at most the sum of the
two prefix bounds. The prefixes may keep different children. A nonzero word
still differentiates the exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_restrict_norm
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff) {D : Set ℂ}
    (hsub : D ⊆ transitionFormulaDomain E sign j α
      (sumPrefixTruncation P1 P2 hcut).terms) {z : ℂ} (hz : z ∈ D)
    (hz1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩)
    (hz2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      z ∈ E.domain sign (PacketLabel.child j α a) ∧
        z ∈ E1.domain sign (PacketLabel.child j α a) ∧
          z ∈ E2.domain sign (PacketLabel.child j α a))
    (hliftC1 : ∀ a ∈ P1.terms ∪ P2.terms,
      (E1.raw sign (PacketLabel.child j α a)).lift =
        (E.raw sign (PacketLabel.child j α a)).lift)
    (hliftC2 : ∀ a ∈ P1.terms ∪ P2.terms,
      (E2.raw sign (PacketLabel.child j α a)).lift =
        (E.raw sign (PacketLabel.child j α a)).lift)
    {K1 K2 B S : ℝ}
    (h1 : ‖E1.transitionRemainder sign j α P1.terms z‖ ≤ K1 * Real.exp (-B * S))
    (h2 : ‖E2.transitionRemainder sign j α P2.terms z‖ ≤ K2 * Real.exp (-B * S)) :
    ‖(sumPrefixTransitionFormulaEvaluation_restrict C1 C2 hfree hlift E sign j α M
        P1 P2 hcut hsub).jet [] z‖ ≤
      (K1 + K2) * Real.exp (-B * S) := by
  have hzP : z ∈ E.domain sign ⟨j.castSucc, α⟩ := (hsub hz).1.2
  have hjet :
      (sumPrefixTransitionFormulaEvaluation_restrict C1 C2 hfree hlift E sign j α M
        P1 P2 hcut hsub).jet [] z =
        (sumPrefixTransitionFormulaEvaluation C1 C2 hfree hlift E sign j α M P1 P2 hcut).jet [] z :=
    rfl
  rw [hjet,
    sumPrefixTransition_jet_eq_remainder C1 C2 hfree hlift E sign j α M P1 P2 hcut (hsub hz),
    sumPrefixTransition_remainder_add C1 C2 hfree hlift E E1 E2 sign j α M P1 P2 hcut
      hzP hz1 hz2 hlift1 hlift2 hchild hliftC1 hliftC2]
  calc ‖E1.transitionRemainder sign j α P1.terms z +
        E2.transitionRemainder sign j α P2.terms z‖
      ≤ ‖E1.transitionRemainder sign j α P1.terms z‖ +
          ‖E2.transitionRemainder sign j α P2.terms z‖ := norm_add_le _ _
    _ ≤ K1 * Real.exp (-B * S) + K2 * Real.exp (-B * S) := add_le_add h1 h2
    _ = (K1 + K2) * Real.exp (-B * S) := by ring

/-- The sum's common-cutoff transition formula, evaluated on the fringe.
The domain is the fringe. The sum keeps the first logarithm, so a nonzero
word of this formula stays with the sum.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
def sumPrefixTransitionFormulaEvaluation_on_fringe
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hcovered : ∀ a ∈ (sumPrefixTruncation P1 P2 hcut).terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a)) :
    FormulaEvaluation E
      (PacketFormula.transition sign j α (sumPrefixTruncation P1 P2 hcut).terms.toList)
      (T.geometry.room sign j).fringe :=
  transitionFormulaEvaluation_on_fringe E sign j α
    (sumPrefixTruncation P1 P2 hcut).terms hparent hcovered

/-- The empty jet of the sum on the fringe is the scalar remainder of the union.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_jet_eq_remainder
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hcovered : ∀ a ∈ (sumPrefixTruncation P1 P2 hcut).terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe) :
    (sumPrefixTransitionFormulaEvaluation_on_fringe C1 C2 hfree hlift E sign j α M
        P1 P2 hcut hparent hcovered).jet [] z =
      E.transitionRemainder sign j α (sumPrefixTruncation P1 P2 hcut).terms z :=
  transitionFormulaEvaluation_on_fringe_jet_eq_remainder E sign j α
    (sumPrefixTruncation P1 P2 hcut).terms hparent hcovered hz

/-- The empty jet of the sum on the fringe is at most the sum of the two
prefix bounds. A nonzero word of the sum still differentiates the first
logarithm's exponential weights.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_norm
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hcovered : ∀ a ∈ (sumPrefixTruncation P1 P2 hcut).terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (hz1 : z ∈ E1.domain sign ⟨j.castSucc, α⟩)
    (hz2 : z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hchild : ∀ a ∈ P1.terms ∪ P2.terms,
      z ∈ E.domain sign (PacketLabel.child j α a) ∧
        z ∈ E1.domain sign (PacketLabel.child j α a) ∧
          z ∈ E2.domain sign (PacketLabel.child j α a))
    (hliftC1 : ∀ a ∈ P1.terms ∪ P2.terms,
      (E1.raw sign (PacketLabel.child j α a)).lift =
        (E.raw sign (PacketLabel.child j α a)).lift)
    (hliftC2 : ∀ a ∈ P1.terms ∪ P2.terms,
      (E2.raw sign (PacketLabel.child j α a)).lift =
        (E.raw sign (PacketLabel.child j α a)).lift)
    {K1 K2 B S : ℝ}
    (h1 : ‖E1.transitionRemainder sign j α P1.terms z‖ ≤ K1 * Real.exp (-B * S))
    (h2 : ‖E2.transitionRemainder sign j α P2.terms z‖ ≤ K2 * Real.exp (-B * S)) :
    ‖(sumPrefixTransitionFormulaEvaluation_on_fringe C1 C2 hfree hlift E sign j α M
        P1 P2 hcut hparent hcovered).jet [] z‖ ≤
      (K1 + K2) * Real.exp (-B * S) := by
  have hsub := fringe_subset_transitionFormulaDomain E sign j α
    (sumPrefixTruncation P1 P2 hcut).terms hparent hcovered
  have hnorm := sumPrefixTransition_restrict_norm C1 C2 hfree hlift E E1 E2 sign j α M
    P1 P2 hcut hsub hz hz1 hz2 hlift1 hlift2 hchild hliftC1 hliftC2 h1 h2
  have hjet :
      (sumPrefixTransitionFormulaEvaluation_on_fringe C1 C2 hfree hlift E sign j α M
          P1 P2 hcut hparent hcovered).jet [] z =
        (sumPrefixTransitionFormulaEvaluation_restrict C1 C2 hfree hlift E sign j α M
          P1 P2 hcut hsub).jet [] z := by
    unfold sumPrefixTransitionFormulaEvaluation_on_fringe transitionFormulaEvaluation_on_fringe
      transitionFormulaEvaluation_restrict sumPrefixTransitionFormulaEvaluation_restrict
      sumPrefixTransitionFormulaEvaluation
    rfl
  rw [hjet]
  exact hnorm

/-- A bound on each input's own prefix is a bound on the sum's union
transition at the same fringe point. A nonempty union reads the first
logarithm on both sides, so the two logarithms must be the same function.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
theorem sumPrefixTransition_fringe_exp_cores
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P1 : PrefixTruncation C1.tree sign j α M)
    (P2 : PrefixTruncation C2.tree sign j α M)
    (hcut : P1.cutoff = P2.cutoff)
    (hparent : (T.geometry.room sign j).fringe ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hcovered : ∀ a ∈ (sumPrefixTruncation P1 P2 hcut).terms,
      (T.geometry.room sign j).fringe ⊆ E.domain sign (PacketLabel.child j α a))
    (hparent1 : (T.geometry.room sign j).fringe ⊆ E1.domain sign ⟨j.castSucc, α⟩)
    (hchild1 : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E1.domain sign (PacketLabel.child j α a))
    (hparent2 : (T.geometry.room sign j).fringe ⊆ E2.domain sign ⟨j.castSucc, α⟩)
    (hchild2 : ∀ a ∈ P1.terms ∪ P2.terms,
      (T.geometry.room sign j).fringe ⊆ E2.domain sign (PacketLabel.child j α a))
    (Φ1 : FormulaEvaluation E1
      (PacketFormula.transition sign j α P1.terms.toList)
      (T.geometry.room sign j).fringe)
    (Φ2 : FormulaEvaluation E2
      (PacketFormula.transition sign j α P2.terms.toList)
      (T.geometry.room sign j).fringe)
    (hparentLift1 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E1.raw sign ⟨j.castSucc, α⟩).lift)
    (hparentLift2 : (E.raw sign ⟨j.castSucc, α⟩).lift =
      (E2.raw sign ⟨j.castSucc, α⟩).lift)
    (hchildLift1 : ∀ a ∈ (P1.terms ∪ P2.terms).toList,
      (E.raw sign (PacketLabel.child j α a)).lift =
        (E1.raw sign (PacketLabel.child j α a)).lift)
    (hchildLift2 : ∀ a ∈ (P1.terms ∪ P2.terms).toList,
      (E.raw sign (PacketLabel.child j α a)).lift =
        (E2.raw sign (PacketLabel.child j α a)).lift)
    (hlogFun : (P1.terms ∪ P2.terms).toList ≠ [] →
      C2.logarithm sign j j = C1.logarithm sign j j)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) {K1 K2 B S : ℝ}
    (h1 : ‖Φ1.jet word z‖ ≤ K1 * Real.exp (-B * S))
    (h2 : ‖Φ2.jet word z‖ ≤ K2 * Real.exp (-B * S)) :
    ‖(sumPrefixTransitionFormulaEvaluation_on_fringe C1 C2 hfree hlift E sign j α M
        P1 P2 hcut hparent hcovered).jet word z‖ ≤
      (K1 + K2) * Real.exp (-B * S) := by
  exact sumFormulaTransition_jet_exp_cores C1 C2 hfree hlift E E1 E2 sign j α
    (P1.terms ∪ P2.terms).toList
    (sumPrefixTransitionFormulaEvaluation_on_fringe C1 C2 hfree hlift E sign j α M
      P1 P2 hcut hparent hcovered)
    (transitionFormulaEvaluation_on_fringe E1 sign j α (P1.terms ∪ P2.terms)
      hparent1 hchild1)
    (transitionFormulaEvaluation_on_fringe E2 sign j α (P1.terms ∪ P2.terms)
      hparent2 hchild2)
    hparentLift1 hparentLift2 hchildLift1 hchildLift2 hlogFun word hz hz hz
    K1 K2 B S
    (sumPrefixTransition_fringe_norm_of_left E1 sign j α M P1 P2 hcut
      hparent1 hchild1 Φ1 word hz h1)
    (sumPrefixTransition_fringe_norm_of_right E2 sign j α M P1 P2 hcut
      hparent2 hchild2 Φ2 word hz h2)

/-- Two uniform transitions of one request bound the sum on that fringe.
The cutoffs agree, and the sum keeps the union of the two truncations.
Each test still has to evaluate the parent and every union child, with the
same raw lifts. A nonempty union needs one shared logarithm.
Source: `04-calculus.tex:101–127,184–196,291–312`. -/
def sumUniformTransition
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (sumPacketCore C1 C2 hfree hlift) (A.test i))
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E2 : ∀ i, PacketEvaluation C2 (A.test i))
    (t : TransitionRequest m) (H : RateThreshold m) (K1 K2 : ℝ)
    (U1 : UniformTransition A E1 t H K1)
    (U2 : UniformTransition A E2 t H K2)
    (hcut : U1.truncation.cutoff = U2.truncation.cutoff)
    (hparent : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      (E i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hcovered : ∀ i, ∀ a ∈ (sumPrefixTruncation U1.truncation U2.truncation hcut).terms,
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆
        (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (hparent1 : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      (E1 i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild1 : ∀ i, ∀ a ∈ U1.truncation.terms ∪ U2.truncation.terms,
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆
        (E1 i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (hparent2 : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      (E2 i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild2 : ∀ i, ∀ a ∈ U1.truncation.terms ∪ U2.truncation.terms,
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆
        (E2 i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (hparentLift1 : ∀ i, ((E i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift =
      ((E1 i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift)
    (hparentLift2 : ∀ i, ((E i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift =
      ((E2 i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift)
    (hchildLift1 : ∀ i, ∀ a ∈ (U1.truncation.terms ∪ U2.truncation.terms).toList,
      ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift =
        ((E1 i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift)
    (hchildLift2 : ∀ i, ∀ a ∈ (U1.truncation.terms ∪ U2.truncation.terms).toList,
      ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift =
        ((E2 i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift)
    (hlogFun : (U1.truncation.terms ∪ U2.truncation.terms).toList ≠ [] →
      C2.logarithm t.sign t.band t.band = C1.logarithm t.sign t.band t.band) :
    UniformTransition A E t H (K1 + K2) := by
  let terms := U1.truncation.terms ∪ U2.truncation.terms
  let D := fun i => (A.test i).admittedRegion H t.sign t.band .fringe
  have sub i : D i ⊆ transitionFormulaDomain (E i) t.sign t.band t.prefixValues terms :=
    fun z hz => ⟨⟨hz.1.1, hparent i hz⟩, fun a ha => hcovered i a ha hz⟩
  let Φ i := (transitionFormulaEvaluation (E i) t.sign t.band t.prefixValues terms).restrict (sub i)
  refine { truncation := sumPrefixTruncation U1.truncation U2.truncation hcut
           truncation_terms := fun a ha => by
             rcases Finset.mem_union.mp ha with h | h
             exacts [U1.truncation_terms a h, U2.truncation_terms a h]
           evaluation := Φ
           estimate := ?_ }
  intro i word hw z hz
  have hz1 : z ∈ transitionFormulaDomain (E1 i) t.sign t.band t.prefixValues terms :=
    ⟨⟨hz.1.1, hparent1 i hz⟩, fun a ha => hchild1 i a ha hz⟩
  have hz2 : z ∈ transitionFormulaDomain (E2 i) t.sign t.band t.prefixValues terms :=
    ⟨⟨hz.1.1, hparent2 i hz⟩, fun a ha => hchild2 i a ha hz⟩
  refine sumFormulaTransition_jet_exp_cores C1 C2 hfree hlift (E i) (E1 i) (E2 i)
    t.sign t.band t.prefixValues terms.toList (Φ i)
    (transitionFormulaEvaluation (E1 i) t.sign t.band t.prefixValues terms)
    (transitionFormulaEvaluation (E2 i) t.sign t.band t.prefixValues terms)
    (hparentLift1 i) (hparentLift2 i) (hchildLift1 i) (hchildLift2 i) hlogFun
    word hz hz1 hz2 K1 K2 t.budget _ ?_ ?_
  · have sub1 : D i ⊆ transitionFormulaDomain (E1 i) t.sign t.band t.prefixValues
        U1.truncation.terms := fun w h =>
      ⟨⟨h.1.1, hparent1 i h⟩, fun a ha => hchild1 i a (Finset.mem_union_left _ ha) h⟩
    have agree := formulaEvaluation_jet_agree
      ((transitionFormulaEvaluation (E1 i) t.sign t.band t.prefixValues U1.truncation.terms).restrict sub1)
      (U1.evaluation i) word hz
    unfold terms
    rw [sumPrefixTransition_jet_eq_left (E1 i) t.sign t.band t.prefixValues t.budget
      U1.truncation U2.truncation hcut word hz1]
    exact (congrArg norm agree).le.trans (U1.estimate i word hw z hz)
  · have sub2 : D i ⊆ transitionFormulaDomain (E2 i) t.sign t.band t.prefixValues
        U2.truncation.terms := fun w h =>
      ⟨⟨h.1.1, hparent2 i h⟩, fun a ha => hchild2 i a (Finset.mem_union_right _ ha) h⟩
    have agree := formulaEvaluation_jet_agree
      ((transitionFormulaEvaluation (E2 i) t.sign t.band t.prefixValues U2.truncation.terms).restrict sub2)
      (U2.evaluation i) word hz
    unfold terms
    rw [sumPrefixTransition_jet_eq_right (E2 i) t.sign t.band t.prefixValues t.budget
      U1.truncation U2.truncation hcut word hz2]
    exact (congrArg norm agree).le.trans (U2.estimate i word hw z hz)

/-- One constant for a sum. It dominates the transition sum `K1 + K2` and,
when both inputs are nonnegative, the absorbed raw-growth constant
`max K1 K2 + log 2`. Source: `04-calculus.tex:59–77,101–127,184–205`. -/
def sumOperationConstant (K1 K2 : ℝ) : ℝ :=
  K1 + K2 + Real.log 2

theorem sumOperationConstant_ge_transition (K1 K2 : ℝ) :
    K1 + K2 ≤ sumOperationConstant K1 K2 := by
  unfold sumOperationConstant
  exact le_add_of_nonneg_right (Real.log_pos one_lt_two).le

theorem sumOperationConstant_ge_growth (K1 K2 : ℝ) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2) :
    max K1 K2 + Real.log 2 ≤ sumOperationConstant K1 K2 := by
  unfold sumOperationConstant
  exact add_le_add_left
    (max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)) (Real.log 2)

theorem sumOperationConstant_pos (K1 K2 : ℝ) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2) :
    0 < sumOperationConstant K1 K2 := by
  unfold sumOperationConstant
  exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) (Real.log_pos one_lt_two)

theorem sumOperationConstant_ge_left (K1 K2 : ℝ) (h2 : 0 ≤ K2) :
    K1 ≤ sumOperationConstant K1 K2 := by
  unfold sumOperationConstant
  exact le_trans (le_add_of_nonneg_right h2)
    (le_add_of_nonneg_right (Real.log_pos one_lt_two).le)

/-- A larger constant still bounds the same transition jets.
Source: `04-calculus.tex:101–127`. -/
def uniformTransition_mono
    {R : PacketRequest m n k b} {ι : Type} {C : PacketCore Tag F n b}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (H : RateThreshold m)
    {K K' : ℝ} (U : UniformTransition A E t H K) (hK : K ≤ K') :
    UniformTransition A E t H K' where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := U.evaluation
  estimate i word hw z hz :=
    (U.estimate i word hw z hz).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))

/-- The sum transition at `sumOperationConstant`. The hypotheses are those of
`sumUniformTransition`. Source: `04-calculus.tex:59–77,101–127,184–205`. -/
def sumUniformTransition_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (sumPacketCore C1 C2 hfree hlift) (A.test i))
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E2 : ∀ i, PacketEvaluation C2 (A.test i))
    (t : TransitionRequest m) (H : RateThreshold m) (K1 K2 : ℝ)
    (U1 : UniformTransition A E1 t H K1)
    (U2 : UniformTransition A E2 t H K2)
    (hcut : U1.truncation.cutoff = U2.truncation.cutoff)
    (hparent : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      (E i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hcovered : ∀ i, ∀ a ∈ (sumPrefixTruncation U1.truncation U2.truncation hcut).terms,
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆
        (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (hparent1 : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      (E1 i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild1 : ∀ i, ∀ a ∈ U1.truncation.terms ∪ U2.truncation.terms,
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆
        (E1 i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (hparent2 : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      (E2 i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild2 : ∀ i, ∀ a ∈ U1.truncation.terms ∪ U2.truncation.terms,
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆
        (E2 i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (hparentLift1 : ∀ i, ((E i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift =
      ((E1 i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift)
    (hparentLift2 : ∀ i, ((E i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift =
      ((E2 i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).lift)
    (hchildLift1 : ∀ i, ∀ a ∈ (U1.truncation.terms ∪ U2.truncation.terms).toList,
      ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift =
        ((E1 i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift)
    (hchildLift2 : ∀ i, ∀ a ∈ (U1.truncation.terms ∪ U2.truncation.terms).toList,
      ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift =
        ((E2 i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).lift)
    (hlogFun : (U1.truncation.terms ∪ U2.truncation.terms).toList ≠ [] →
      C2.logarithm t.sign t.band t.band = C1.logarithm t.sign t.band t.band) :
    UniformTransition A E t H (sumOperationConstant K1 K2) :=
  uniformTransition_mono A E t H
    (sumUniformTransition C1 C2 hfree hlift A E E1 E2 t H K1 K2 U1 U2 hcut
      hparent hcovered hparent1 hchild1 hparent2 hchild2
      hparentLift1 hparentLift2 hchildLift1 hchildLift2 hlogFun)
    (sumOperationConstant_ge_transition K1 K2)

/-- A `logPlusNorm` bound with a larger nonnegative coefficient.
Source: `04-calculus.tex:59–77`. -/
theorem logPlusNorm_bound_mono {z : ℂ} {A B S Exc : ℝ}
    (h : logPlusNorm z ≤ A * S + A * Exc) (hA : A ≤ B) (hS : 0 ≤ S) (hExc : 0 ≤ Exc) :
    logPlusNorm z ≤ B * S + B * Exc := by
  refine h.trans ?_
  have hsum : 0 ≤ S + Exc := add_nonneg hS hExc
  calc
    A * S + A * Exc = A * (S + Exc) := (mul_add A S Exc).symm
    _ ≤ B * (S + Exc) := mul_le_mul_of_nonneg_right hA hsum
    _ = B * S + B * Exc := mul_add B S Exc

/-- Requested raw growth of the sum at `sumOperationConstant`. Both input
constants are nonnegative, and the complex scale is at least one.
Source: `04-calculus.tex:59–77,184–205`. -/
theorem sumPacketCore_raw_growth_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hS : (1 : ℝ) ≤ ((T.geometry.determination sign j).scale j z).re)
    {K1 K2 : ℝ}
    (h1 : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * ((T.geometry.determination sign j).scale j z).re +
        K1 * T.path.enteringExceptional j)
    (h2 : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K2 * ((T.geometry.determination sign j).scale j z).re +
        K2 * T.path.enteringExceptional j)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      sumOperationConstant K1 K2 * ((T.geometry.determination sign j).scale j z).re +
        sumOperationConstant K1 K2 * T.path.enteringExceptional j :=
  logPlusNorm_bound_mono
    (sumPacketCore_raw_growth C1 C2 hfree hlift E E1 E2 hmem hlift1 hlift2
      word hz covered hS h1 h2)
    (sumOperationConstant_ge_growth K1 K2 hK1 hK2)
    (zero_le_one.trans hS) (enteringExceptional_nonneg T.path j)

/-- Near-side raw growth of the sum at the same constant.
Source: `04-calculus.tex:59–77,184–196`. -/
theorem sumPacketCore_raw_side_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).nearSide)
    (covered : z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hS : (1 : ℝ) ≤ ((T.geometry.determination sign j).scale j z).re)
    {K1 K2 : ℝ}
    (h1 : logPlusNorm ((E1.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * ((T.geometry.determination sign j).scale j z).re)
    (h2 : logPlusNorm ((E2.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K2 * ((T.geometry.determination sign j).scale j z).re)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) :
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      sumOperationConstant K1 K2 *
        ((T.geometry.determination sign j).scale j z).re :=
  (sumPacketCore_raw_side C1 C2 hfree hlift E E1 E2 hmem hlift1 hlift2
      word hz covered hS h1 h2).trans
    (mul_le_mul_of_nonneg_right (sumOperationConstant_ge_growth K1 K2 hK1 hK2)
      (zero_le_one.trans hS))

/-- A safe column remains safe at a larger constant when every ready scale
that the column reads is nonnegative. Source: `03-separation.tex:149–172`. -/
theorem safeColumn_mono
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (H : RateThreshold m) {K K' u : ℝ}
    (hC : SafeColumn E H K u) (hK : K ≤ K')
    (hS : ∀ (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        0 ≤ ((T.geometry.determination sign j).scale j z).re) :
    SafeColumn E H K' u where
  growth sign j α word hw z hz hre hready hd :=
    (hC.growth sign j α word hw z hz hre hready hd).trans
      (mul_le_mul_of_nonneg_right hK (hS sign j z hz.1 hready.2))
  entering sign j h α hent word hw z hcol hdom hready hd hwindow :=
    (hC.entering sign j h α hent word hw z hcol hdom hready hd hwindow).trans
      (mul_le_mul_of_nonneg_right hK (hS sign j z hdom hready.2))
  background_growth sign j α l hreq word hw z hz hre hready hd :=
    (hC.background_growth sign j α l hreq word hw z hz hre hready hd).trans
      (mul_le_mul_of_nonneg_right hK (hS sign j z hz.1 hready.2))
  background_entering sign j h α l hreq hent word hw z hcol hdom hready hd hwindow :=
    (hC.background_entering sign j h α l hreq hent word hw z hcol hdom hready hd hwindow).trans
      (mul_le_mul_of_nonneg_right hK (hS sign j z hdom hready.2))

/-- The shared safe column at `sumOperationConstant`. The abscissa stays the
one shared by the two inputs, and the ready scale is at least one.
Source: `03-separation.tex:149–172`; `04-calculus.tex:59–77,184–196`. -/
theorem sumPacketCore_safeColumn_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (H : RateThreshold m) {K1 K2 u : ℝ}
    (hS : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      H.Ready T.path z.re → (1 : ℝ) ≤ ((T.geometry.determination sign j).scale j z).re)
    (cover : ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
      T.InWindow H z.re → T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      z ∈ E.domain sign ⟨j.castSucc, α⟩ ∧ z ∈ E1.domain sign ⟨j.castSucc, α⟩ ∧
        z ∈ E2.domain sign ⟨j.castSucc, α⟩)
    (hbg : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
      RequestedBackgroundLabel R sign j α l → z ∈ (T.geometry.room sign j).domain →
        T.InWindow H z.re → T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
        z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ ∧
          z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hlift1 : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hliftj : ∀ (sign : Bool) (j : Fin m), E.lift sign j = E1.lift sign j)
    (hC1 : SafeColumn E1 H K1 u) (hC2 : SafeColumn E2 H K2 u)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) :
    SafeColumn E H (sumOperationConstant K1 K2) u :=
  safeColumn_mono E H
    (sumPacketCore_safeColumn C1 C2 hfree hlift E E1 E2 H hS cover hbg hlift1 hlift2
      hliftj hC1 hC2)
    (sumOperationConstant_ge_growth K1 K2 hK1 hK2)
    (fun sign j z hz hready => zero_le_one.trans (hS sign j z hz hready))

/-- A background join bound of the first summand enlarges to the sum constant.
The exponential factor is nonnegative. Source: `04-calculus.tex:184–205,291–312`. -/
theorem sumPacketCore_background_join_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    {K1 K2 P C : ℝ} (hK2 : 0 ≤ K2)
    (hbound : ‖(E1.background sign j l).jet [] z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      K1 * Real.exp (-P * C)) :
    ‖(E.background sign j l).jet [] z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      sumOperationConstant K1 K2 * Real.exp (-P * C) :=
  (sumPacketCore_background_join C1 C2 hfree hlift E E1 sign j h l hz hliftj hliftNext
      hbound).trans
    (mul_le_mul_of_nonneg_right (sumOperationConstant_ge_left K1 K2 hK2)
      (Real.exp_nonneg _))

/-- A background fringe bound of the first summand enlarges to the sum constant.
Source: `04-calculus.tex:184–205,291–312`. -/
theorem sumPacketCore_background_fringe_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    {K1 K2 P C : ℝ} (hK2 : 0 ≤ K2)
    (hbound : ‖(E1.background sign j l).jet [] z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      K1 * Real.exp (-P * C)) :
    ‖(E.background sign j l).jet [] z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      sumOperationConstant K1 K2 * Real.exp (-P * C) :=
  (sumPacketCore_background_fringe C1 C2 hfree hlift E E1 sign j h l hz hliftj hliftNext
      hbound).trans
    (mul_le_mul_of_nonneg_right (sumOperationConstant_ge_left K1 K2 hK2)
      (Real.exp_nonneg _))

/-- A background join difference copies at every derivative word. The collar
of band `j` lies in the next band. Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_background_join_word
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    (word : List (ComplexDerivativeSlot (n + k))) {B : ℝ}
    (hbound : ‖(E1.background sign j l).jet word z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤ B) :
    ‖(E.background sign j l).jet word z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤ B := by
  have hnext : z ∈ (T.geometry.room sign ⟨j.val + 1, h⟩).domain :=
    T.geometry.entering_overlap sign ⟨j.val + 1, h⟩ (Nat.succ_pos _) hz
  rw [sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign j l hz.1 hliftj word,
    sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign ⟨j.val + 1, h⟩ l
      hnext hliftNext word]
  exact hbound

/-- A background fringe difference copies at every derivative word.
Source: `04-calculus.tex:141–158,291–312`. -/
theorem sumPacketCore_background_fringe_word
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    (word : List (ComplexDerivativeSlot (n + k))) {B : ℝ}
    (hbound : ‖(E1.background sign j l).jet word z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤ B) :
    ‖(E.background sign j l).jet word z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤ B := by
  have hnext : z ∈ (T.geometry.room sign ⟨j.val + 1, h⟩).domain :=
    T.geometry.fringe_overlap sign j h hz
  rw [sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign j l hz.1 hliftj word,
    sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign ⟨j.val + 1, h⟩ l
      hnext hliftNext word]
  exact hbound

/-- A background join difference at every word enlarges to the sum constant.
The exponential factor is nonnegative. Source: `04-calculus.tex:141–158`. -/
theorem sumPacketCore_background_join_word_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {K1 K2 P C : ℝ} (hK2 : 0 ≤ K2)
    (hbound : ‖(E1.background sign j l).jet word z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
      K1 * Real.exp (-P * C)) :
    ‖(E.background sign j l).jet word z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
      sumOperationConstant K1 K2 * Real.exp (-P * C) :=
  (sumPacketCore_background_join_word C1 C2 hfree hlift E E1 sign j h l hz
      hliftj hliftNext word hbound).trans
    (mul_le_mul_of_nonneg_right (sumOperationConstant_ge_left K1 K2 hK2)
      (Real.exp_nonneg _))

/-- A background fringe difference at every word enlarges to the sum constant.
Source: `04-calculus.tex:141–158,291–312`. -/
theorem sumPacketCore_background_fringe_word_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftNext : E.lift sign ⟨j.val + 1, h⟩ = E1.lift sign ⟨j.val + 1, h⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {K1 K2 P C : ℝ} (hK2 : 0 ≤ K2)
    (hbound : ‖(E1.background sign j l).jet word z -
        (E1.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
      K1 * Real.exp (-P * C)) :
    ‖(E.background sign j l).jet word z -
        (E.background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
      sumOperationConstant K1 K2 * Real.exp (-P * C) :=
  (sumPacketCore_background_fringe_word C1 C2 hfree hlift E E1 sign j h l hz
      hliftj hliftNext word hbound).trans
    (mul_le_mul_of_nonneg_right (sumOperationConstant_ge_left K1 K2 hK2)
      (Real.exp_nonneg _))

/-- An empty background-transition bound of the first summand enlarges to the
sum constant. Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_backgroundTransition_norm_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j terms.toList) D)
    (Φ1 : FormulaEvaluation E1
      (PacketFormula.backgroundTransition l sign j terms.toList) D1)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1)
    (hroom : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftChild : ∀ a ∈ terms,
      (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
        (E1.backgroundRaw l sign (PacketLabel.child j 0 a)).lift)
    {K1 K2 P C : ℝ} (hK2 : 0 ≤ K2)
    (h1 : ‖Φ1.jet [] z‖ ≤ K1 * Real.exp (-P * C)) :
    ‖Φ.jet [] z‖ ≤ sumOperationConstant K1 K2 * Real.exp (-P * C) := by
  rw [sumPacketCore_backgroundTransition_jet C1 C2 hfree hlift E E1 l sign j terms
    Φ Φ1 hz hz1 hroom hliftj hliftChild]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (sumOperationConstant_ge_left K1 K2 hK2) (Real.exp_nonneg _))

/-- A background-transition bound of the first summand enlarges to the sum
constant at every derivative word. Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_backgroundTransition_norm_word_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j terms.toList) D)
    (Φ1 : FormulaEvaluation E1
      (PacketFormula.backgroundTransition l sign j terms.toList) D1)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1)
    (hliftj : E.lift sign j = E1.lift sign j)
    (hliftChild : ∀ a ∈ terms,
      (E.backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
        (E1.backgroundRaw l sign (PacketLabel.child j 0 a)).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    {K1 K2 P C : ℝ} (hK2 : 0 ≤ K2)
    (h1 : ‖Φ1.jet word z‖ ≤ K1 * Real.exp (-P * C)) :
    ‖Φ.jet word z‖ ≤ sumOperationConstant K1 K2 * Real.exp (-P * C) := by
  rw [sumPacketCore_backgroundTransition_jet_word C1 C2 hfree hlift E E1 l sign j terms
    Φ Φ1 hz hz1 hliftj hliftChild word]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (sumOperationConstant_ge_left K1 K2 hK2) (Real.exp_nonneg _))

/-- The first summand's background transition, read on the sum. The truncation
is the first background tree's truncation. Every derivative jet copies, and
the constant enlarges once the second constant is nonnegative. The zero child
is the next band's zero prefix on the fringe.
Source: `04-calculus.tex:141–158,184–205,291–312`. -/
def sumUniformBackgroundTransition
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (sumPacketCore C1 C2 hfree hlift) (A.test i))
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m)
    (K1 K2 : ℝ) (hK2 : 0 ≤ K2)
    (U1 : UniformBackgroundTransition A E1 l sign j M H K1)
    (hchild : ∀ i, ∀ a ∈ U1.truncation.terms,
      (A.test i).admittedRegion H sign j .fringe ⊆
        (E i).backgroundRawDomain l sign (PacketLabel.child j 0 a))
    (hliftj : ∀ i, (E i).lift sign j = (E1 i).lift sign j)
    (hliftChild : ∀ i, ∀ a ∈ U1.truncation.terms,
      ((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).lift =
        ((E1 i).backgroundRaw l sign (PacketLabel.child j 0 a)).lift) :
    UniformBackgroundTransition A E l sign j M H (sumOperationConstant K1 K2) := by
  have sub i : (A.test i).admittedRegion H sign j .fringe ⊆
      backgroundTransitionFormulaDomain (E i) l sign j U1.truncation.terms :=
    fun z hz => ⟨hz.1.1, fun a ha => hchild i a ha hz⟩
  let Φ i := (backgroundTransitionFormulaEvaluation (E i) l sign j U1.truncation.terms).restrict (sub i)
  refine
    { truncation := sumPacketCore_backgroundTruncation C1 C2 hfree hlift l sign j
        (0 : Space j.val) M U1.truncation
      cutoff_positive := U1.cutoff_positive
      truncation_terms := U1.truncation_terms
      evaluation := Φ
      estimate := ?_
      zero_child := ?_ }
  · intro i word hw z hz
    exact sumPacketCore_backgroundTransition_norm_word_at_sumConstant
      C1 C2 hfree hlift (E i) (E1 i) l sign j U1.truncation.terms
      (Φ i)
      (U1.evaluation i) hz hz (hliftj i) (hliftChild i) word hK2
      (U1.estimate i word hw z hz)
  · intro i hnext word _ z hz
    have hcoord : Fin.snoc (0 : Space j.val) (0 : ℝ) = (0 : Space (j.val + 1)) := by
      funext t
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro a
        simp
    have hlabel : PacketLabel.child j (0 : Space j.val) (0 : ℝ) =
        (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, (0 : Space (j.val + 1))⟩ :
          PacketLabel m) := by
      rw [packetLabel_child_castSucc j (0 : Space j.val) 0 hnext]
      exact congrArg (fun α : Space (j.val + 1) =>
        (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) hcoord
    rw [hlabel]
    exact (E i).background_zero_value l sign ⟨j.val + 1, hnext⟩ word z
      ((A.test i).geometry.fringe_overlap sign j hnext hz.1)

private theorem mem_normalization_atoms {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (ν : Space m) (c : PacketAtom C) :
    c ∈ (PacketFormula.normalization sign j ν).atoms ↔
      ∃ i : Fin m, c = PacketAtom.logarithm sign j i := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.atoms]
  rw [formula_sum_atoms]
  constructor
  · rintro ⟨f, hf, hc⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    simp only [PacketFormula.atoms, List.mem_append, List.mem_nil_iff, false_or,
      List.mem_singleton] at hc
    exact ⟨i, hc⟩
  · rintro ⟨i, rfl⟩
    refine ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simp [PacketFormula.atoms]

private theorem normalization_regular {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).RegularAt v x := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.RegularAt]
  refine formula_sum_regular _ v ?_ x
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  simp [PacketFormula.RegularAt]

private theorem normalization_eval {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) *
        Complex.exp (v (PacketAtom.logarithm sign j i) x)) := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.eval]
  refine congrArg Complex.exp ?_
  rw [formula_sum_eval, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [PacketFormula.eval]

private theorem normalization_jet_crossCore
    {C C' : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (v' : PacketAtom C' → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W)
    (hlog : ∀ i : Fin m, EqOn (v (PacketAtom.logarithm sign j i))
      (v' (PacketAtom.logarithm sign j i)) W)
    (word : List (ComplexDerivativeSlot (n + k)))
    {y : ComplexSpace (n + k)} (hy : y ∈ W) :
    complexIndependentJet word
        ((PacketFormula.normalization sign j ν).eval v) y =
      complexIndependentJet word
        ((PacketFormula.normalization (C := C') sign j ν).eval v') y := by
  have hfun : EqOn ((PacketFormula.normalization sign j ν).eval v)
      ((PacketFormula.normalization (C := C') sign j ν).eval v') W := by
    intro x hx
    rw [normalization_eval sign j ν v x, normalization_eval sign j ν v' x]
    refine congrArg Complex.exp (Finset.sum_congr rfl ?_)
    intro i _
    rw [hlog i hx]
  have hnear : (PacketFormula.normalization sign j ν).eval v =ᶠ[𝓝 y]
      (PacketFormula.normalization (C := C') sign j ν).eval v' := by
    filter_upwards [hW.mem_nhds hy] with x hx
    exact hfun hx
  exact (complexIndependentJet_eventuallyEq hnear word).self_of_nhds

/-- Local representatives of the current band's logarithms determine every
independent jet of the normalization formula. The domain is that band's room.
Source: `04-calculus.tex:101–127,147–158`; `05-elimination.tex:687–705`. -/
def normalizationFormulaEvaluation
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (ν : Space m) :
    FormulaEvaluation E (PacketFormula.normalization sign j ν)
      ((T.geometry.room sign j).domain) := by
  classical
  let atomValue : ℂ → PacketAtom C → ComplexSpace (n + k) → ℂ := fun z a x =>
    if hza : z ∈ a.domain E then
      a.function.value (chosenAtomRep E a z hza) x
    else
      0
  let formulaJet : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ := fun word z =>
    if hz : z ∈ (T.geometry.room sign j).domain then
      complexIndependentJet word
        ((PacketFormula.normalization sign j ν).eval (atomValue z))
        (T.input z)
    else
      0
  refine {
    atom_domains := ?_
    jet := formulaJet
    local_formula := ?_ }
  · intro a ha z hz
    obtain ⟨i, rfl⟩ := (mem_normalization_atoms sign j ν a).1 ha
    simpa [PacketAtom.domain] using hz
  · intro z hz
    have hL : ∀ i : Fin m, z ∈ (PacketAtom.logarithm sign j i).domain E := by
      intro i
      simpa [PacketAtom.domain] using hz
    let logDom : Fin m → Set (ComplexSpace (n + k)) := fun i =>
      (PacketAtom.logarithm sign j i).function.domain
        (chosenAtomRep E (PacketAtom.logarithm sign j i) z (hL i))
    let W : Set (ComplexSpace (n + k)) := ⋂ i, logDom i
    let v := atomValue z
    refine ⟨W, v, ?_, ?_, ?_, ?_, ?_⟩
    · exact isOpen_iInter_of_finite fun i =>
        (PacketAtom.logarithm sign j i).function.domain_open _
    · exact mem_iInter.mpr fun i => (chosenAtomRep_spec E _ z (hL i)).1
    · intro atom hatom
      obtain ⟨i, rfl⟩ := (mem_normalization_atoms sign j ν atom).1 hatom
      refine ⟨chosenAtomRep E (PacketAtom.logarithm sign j i) z (hL i),
        (chosenAtomRep_spec E (PacketAtom.logarithm sign j i) z (hL i)).2, ?_, ?_⟩
      · intro x hx
        exact mem_iInter.mp hx i
      · intro x _
        unfold v atomValue
        rw [dite_eq_left (hL i)]
    · intro x _
      exact normalization_regular sign j ν v x
    · intro word
      unfold formulaJet
      rw [dite_eq_left hz]

/-- The empty jet of a normalization is the exponential of the weighted
current scales. Each scale is the exponential of that node's logarithm.
Source: `04-calculus.tex:101–127,147–158`; `05-elimination.tex:687–705`. -/
theorem normalizationFormula_jet_eq
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (ν : Space m) {D : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.normalization sign j ν) D)
    {z : ℂ} (hz : z ∈ D) (hroom : z ∈ (T.geometry.room sign j).domain) :
    Φ.jet [] z =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) *
        ((T.geometry.determination sign j).scale i z)) := by
  obtain ⟨_W, v, _, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  have hpoint : Φ.jet [] z =
      (PacketFormula.normalization sign j ν).eval v (T.input z) := by
    simpa [complexIndependentJet] using hjet []
  have hval : ∀ a ∈ (PacketFormula.normalization sign j ν).atoms,
      v a (T.input z) = (a.evaluation E).jet [] z := by
    intro a ha
    obtain ⟨r, htag, hsub, heq⟩ := hreps a ha
    have hin : T.input z ∈ a.function.domain r := hsub hWz
    have hv : v a (T.input z) = a.function.value r (T.input z) := heq hWz
    have hrep : (a.evaluation E).jet [] z = a.function.value r (T.input z) := by
      simpa [complexIndependentJet] using
        evaluation_jet_at_representative (a.evaluation E) (Φ.atom_domains a ha hz)
          ⟨r, hin, htag⟩ []
    exact hv.trans hrep.symm
  rw [hpoint, normalization_eval]
  refine congrArg Complex.exp (Finset.sum_congr rfl ?_)
  intro i _
  have hvlog := hval (PacketAtom.logarithm sign j i)
    ((mem_normalization_atoms sign j ν _).2 ⟨i, rfl⟩)
  dsimp only [PacketAtom.evaluation] at hvlog
  rw [hvlog, E.logarithm_identity sign j i z hroom, ← BandDetermination.scale]

/-- Every normalization jet of the sum equals the first summand's. The sum
keeps that summand's logarithms, and equal band lifts identify the
representatives. Source: `04-calculus.tex:147–158,184–205`;
`05-elimination.tex:687–705`. -/
theorem sumPacketCore_normalization_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (ν : Space m)
    {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.normalization sign j ν) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.normalization sign j ν) D1)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    Φ.jet word z = Φ1.jet word z := by
  obtain ⟨W, v, hW, hWz, hreps, _, hjet⟩ := Φ.local_formula z hz
  obtain ⟨W1, v1, hW1, hWz1, hreps1, _, hjet1⟩ := Φ1.local_formula z hz1
  rw [hjet word, hjet1 word]
  refine normalization_jet_crossCore sign j ν v v1 (hW.inter hW1) ?_ word ⟨hWz, hWz1⟩
  intro i x hx
  have hmem : PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j i ∈
      (PacketFormula.normalization (C := sumPacketCore C1 C2 hfree hlift) sign j ν).atoms :=
    (mem_normalization_atoms sign j ν _).2 ⟨i, rfl⟩
  have hmem1 : PacketAtom.logarithm (C := C1) sign j i ∈
      (PacketFormula.normalization (C := C1) sign j ν).atoms :=
    (mem_normalization_atoms sign j ν _).2 ⟨i, rfl⟩
  obtain ⟨r, htag, hsub, heq⟩ := hreps _ hmem
  obtain ⟨r1, htag1, hsub1, heq1⟩ := hreps1 _ hmem1
  have htags :
      (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j i).function.tag r =
        (PacketAtom.logarithm (C := C1) sign j i).function.tag r1 := by
    have hleft :
        (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j i).function.tag r =
          E.lift sign j := by
      have htag' :
          (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j i).function.tag r =
            (E.logarithm sign j i).lift := by
        simpa [PacketAtom.evaluation] using htag
      exact htag'.trans (E.logarithm_lift sign j i)
    have hright :
        (PacketAtom.logarithm (C := C1) sign j i).function.tag r1 = E1.lift sign j := by
      have htag' :
          (PacketAtom.logarithm (C := C1) sign j i).function.tag r1 =
            (E1.logarithm sign j i).lift := by
        simpa [PacketAtom.evaluation] using htag1
      exact htag'.trans (E1.logarithm_lift sign j i)
    exact hleft.trans (hliftj.trans hright.symm)
  have hval :=
    (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j i).function.overlap
      r r1 htags ⟨hsub hx.1, hsub1 hx.2⟩
  exact (heq hx.1).trans (hval.trans (heq1 hx.2).symm)

/-- A normalization loss of the first summand is a normalization loss of the
sum. The formula reads only the first logarithms, so the same real bound
covers a cutoff cost, a join weight plus a vanishing loss, and a later-join
loss. Source: `03-separation.tex:187–204`; `04-calculus.tex:147–158,184–205`. -/
theorem sumPacketCore_normalization_loss
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j : Fin m) (ν : Space m)
    {D D1 : Set ℂ}
    (Φ : FormulaEvaluation E (PacketFormula.normalization sign j ν) D)
    (Φ1 : FormulaEvaluation E1 (PacketFormula.normalization sign j ν) D1)
    {z : ℂ} (hz : z ∈ D) (hz1 : z ∈ D1)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k)))
    {B : ℝ} (h1 : logPlusNorm (Φ1.jet word z) ≤ B) :
    logPlusNorm (Φ.jet word z) ≤ B := by
  rw [sumPacketCore_normalization_jet C1 C2 hfree hlift E E1 sign j ν Φ Φ1
    hz hz1 hliftj word]
  exact h1

private def secondJoinNode {C : PacketCore Tag F n b} {j : Fin m}
    {M : SourceMechanism C j}
    (h : ∃ (node : Fin m) (earlier : node < j), M = .join node earlier) : Fin m :=
  Classical.choose h

private theorem secondJoinEarlier {C : PacketCore Tag F n b} {j : Fin m}
    {M : SourceMechanism C j}
    (h : ∃ (node : Fin m) (earlier : node < j), M = .join node earlier) :
    secondJoinNode h < j :=
  Classical.choose (Classical.choose_spec h)

private theorem secondJoin_eq {C : PacketCore Tag F n b} {j : Fin m}
    {M : SourceMechanism C j}
    (h : ∃ (node : Fin m) (earlier : node < j), M = .join node earlier) :
    M = .join (secondJoinNode h) (secondJoinEarlier h) :=
  Classical.choose_spec (Classical.choose_spec h)

/-- A join source of the second summand is a join source of the sum. The
collar and the join cost do not use a cutoff index. A cutoff source of that
summand stays on its own index. Source: `03-separation.tex:174–204`;
`04-calculus.tex:184–205`. -/
def sumJoinSource
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E2 sign j H)
    (node : Fin m) (earlier : node < j)
    (hmech : S.mechanism = .join node earlier) :
    PacketSource E sign j H where
  mechanism := .join node earlier
  value := S.value
  support := by
    intro z hz
    have hsup : z ∈ SourceMechanism.region E2 sign S.mechanism := S.support hz
    rw [hmech] at hsup
    simpa [SourceMechanism.region] using hsup
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    have hcmp := S.cost_comparison z hz hready hne
    rw [hmech] at hcmp
    simpa [SourceMechanism.baseline] using hcmp
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

/-- A raw source list of the sum when the second list uses only joins.
The first list keeps its cutoff mechanisms. The defect adds, so the two
lists are read in order. Source: `03-separation.tex:174–205`;
`04-calculus.tex:184–205`. -/
def sumPacketCore_raw_sourceDecomposition_of_joins
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier) :
    SourceDecomposition E sign j (.raw sign ⟨j.castSucc, α⟩) word direction H where
  count := S1.count + S2.count
  source := Fin.append
    (fun q => sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S1.source q))
    (fun q => sumJoinSource C1 C2 hfree hlift E E2 (S2.source q)
      (secondJoinNode (hjoin q)) (secondJoinEarlier (hjoin q))
      (secondJoin_eq (hjoin q)))
  atom_domain := hmem
  exact_sum := by
    intro z hz
    have hd : T.MainDemandAt R sign ⟨j.castSucc, α⟩ z := hz.2
    have hdef := sumPacketCore_raw_liftedDefect_on_room C1 C2 hfree hlift E E1 E2
      hd.requestedMainLabel hz.1.1.1 ⟨hmem hz, S1.atom_domain hz, S2.atom_domain hz⟩
      hlift1 hlift2 word direction
    have hsum1 := S1.exact_sum z hz
    have hsum2 := S2.exact_sum z hz
    have hE :
        liftedDefect (PacketAtom.evaluation E (PacketAtom.raw sign ⟨j.castSucc, α⟩))
            word direction z =
          liftedDefect (E.raw sign ⟨j.castSucc, α⟩) word direction z := rfl
    have hE1 :
        liftedDefect (PacketAtom.evaluation E1 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
            word direction z =
          liftedDefect (E1.raw sign ⟨j.castSucc, α⟩) word direction z := rfl
    have hE2 :
        liftedDefect (PacketAtom.evaluation E2 (PacketAtom.raw sign ⟨j.castSucc, α⟩))
            word direction z =
          liftedDefect (E2.raw sign ⟨j.castSucc, α⟩) word direction z := rfl
    rw [hE, hdef, ← hE1, ← hE2, hsum1, hsum2, Fin.sum_univ_add]
    refine congr_arg₂ HAdd.hAdd ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro q _
      rw [Fin.append_left]
      rfl
    · refine Finset.sum_congr rfl ?_
      intro q _
      rw [Fin.append_right]
      rfl
  root_count := by
    intro h0
    rw [S1.root_count h0, S2.root_count h0]

private theorem rawJoinSource_castAdd
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier)
    (i : Fin S1.count) :
    (sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source
      (Fin.castAdd S2.count i) =
      sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S1.source i) := by
  have hsource :
      (sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
          word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source =
        Fin.append
          (fun q => sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S1.source q))
          (fun q => sumJoinSource C1 C2 hfree hlift E E2 (S2.source q)
            (secondJoinNode (hjoin q)) (secondJoinEarlier (hjoin q))
            (secondJoin_eq (hjoin q))) := rfl
  rw [hsource, Fin.append_left]

private theorem rawJoinSource_natAdd
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier)
    (i : Fin S2.count) :
    (sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source
      (Fin.natAdd S1.count i) =
      sumJoinSource C1 C2 hfree hlift E E2 (S2.source i)
        (secondJoinNode (hjoin i)) (secondJoinEarlier (hjoin i))
        (secondJoin_eq (hjoin i)) := by
  have hsource :
      (sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
          word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source =
        Fin.append
          (fun q => sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc (S1.source q))
          (fun q => sumJoinSource C1 C2 hfree hlift E E2 (S2.source q)
            (secondJoinNode (hjoin q)) (secondJoinEarlier (hjoin q))
            (secondJoin_eq (hjoin q))) := rfl
  rw [hsource, Fin.append_right]

/-- The concatenated raw list has as many terms as the two input lists.
Source: `03-separation.tex:174–205`. -/
theorem sumPacketCore_raw_sourceDecomposition_of_joins_count
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier) :
    (sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).count =
      S1.count + S2.count := rfl

/-- A common precision of the two raw lists is a precision of the
concatenation. Source: `03-separation.tex:174–205`. -/
theorem sumPacketCore_raw_sourceDecomposition_of_joins_precision
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier)
    {P : ℝ} (h1 : ∀ q, P ≤ (S1.source q).precision)
    (h2 : ∀ q, P ≤ (S2.source q).precision)
    (q : Fin (S1.count + S2.count)) :
    P ≤ ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source q).precision := by
  refine Fin.addCases ?_ ?_ q
  · intro i
    rw [rawJoinSource_castAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i]
    exact h1 i
  · intro i
    rw [rawJoinSource_natAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i]
    exact h2 i

/-- A common cost floor of the two raw lists is a cost floor of the
concatenation. Source: `03-separation.tex:174–205`. -/
theorem sumPacketCore_raw_sourceDecomposition_of_joins_costLower
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier)
    {P : ℝ} (h1 : ∀ q, P ≤ (S1.source q).costLower)
    (h2 : ∀ q, P ≤ (S2.source q).costLower)
    (q : Fin (S1.count + S2.count)) :
    P ≤ ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source q).costLower := by
  refine Fin.addCases ?_ ?_ q
  · intro i
    rw [rawJoinSource_castAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i]
    exact h1 i
  · intro i
    rw [rawJoinSource_natAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i]
    exact h2 i

/-- Each prefactor of the concatenated raw list is at most the sum constant.
Source: `03-separation.tex:174–205`; `04-calculus.tex:59–77`. -/
theorem sumPacketCore_raw_sourceDecomposition_of_joins_prefactor
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier)
    {K1 K2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (h1 : ∀ q, (S1.source q).prefactor ≤ K1)
    (h2 : ∀ q, (S2.source q).prefactor ≤ K2)
    (q : Fin (S1.count + S2.count)) :
    ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source q).prefactor ≤
      sumOperationConstant K1 K2 := by
  refine Fin.addCases ?_ ?_ q
  · intro i
    rw [rawJoinSource_castAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i]
    exact (h1 i).trans (sumOperationConstant_ge_left K1 K2 hK2)
  · intro i
    rw [rawJoinSource_natAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i]
    exact (h2 i).trans
      ((le_add_of_nonneg_left hK1).trans (sumOperationConstant_ge_transition K1 K2))

private inductive RequestedSourceWitness
    {R : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {C : PacketCore Tag F n b} (a : PacketAtom C) : Type where
  | raw (α : Space j.val) (ha : a = .raw sign ⟨j.castSucc, α⟩)
      (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
  | background (l : Fin m) (ha : a = .background sign j l)
  | tree (l : Fin m) (α : Space j.val)
      (ha : a = .backgroundRaw l sign ⟨j.castSucc, α⟩)
      (hlabel : RequestedBackgroundLabel R sign j α l)

private def requestedSourceWitness
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (h : RequestedSourceObject R sign j a) :
    RequestedSourceWitness (R := R) (sign := sign) (j := j) a :=
  Classical.choice <| by
    rcases h with hraw | hrest
    · obtain ⟨α, ha, hmem⟩ := hraw
      exact ⟨.raw α ha hmem⟩
    rcases hrest with hback | htree
    · obtain ⟨l, ha⟩ := hback
      exact ⟨.background l ha⟩
    · obtain ⟨l, α, ha, hlabel⟩ := htree
      exact ⟨.tree l α ha hlabel⟩

/-- A requested source of the sum. A background or a background tree is the
first summand's list. A raw label concatenates a join-only list from the
second summand. A cutoff source of that summand stays on its own index.
Source: `03-separation.tex:174–205`; `04-calculus.tex:184–205`. -/
def sumPacketCore_requested_sourceDecomposition
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (sumPacketCore C1 C2 hfree hlift))
    (hobj : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j)
    (Sback : ∀ l, SourceDecomposition E1 sign j (.background sign j l)
      word direction H)
    (Stree : ∀ l α, RequestedBackgroundLabel R sign j α l →
      SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
        word direction H)
    (hD : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hmain : ∀ α, T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hsub : ∀ l α, RequestedBackgroundLabel R sign j α l →
      (T.geometry.room sign j).domain ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (S1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hlift1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (q : Fin (S2 α hmem).count),
      ∃ (node : Fin m) (earlier : node < j),
        ((S2 α hmem).source q).mechanism = .join node earlier) :
    SourceDecomposition E sign j a word direction H :=
  match requestedSourceWitness (R := R) (sign := sign) (j := j) hobj with
  | .raw α ha hmem =>
    ha.symm ▸
      sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
        word direction H (hmain α) (S1 α hmem) (S2 α hmem)
        hdom hliftc (hlift1 α hmem) (hlift2 α hmem) (hjoin α hmem)
  | .background l ha =>
    ha.symm ▸
      sumPacketCore_background_sourceDecomposition C1 C2 hfree hlift E E1
        sign j l word direction H (Sback l) hdom hliftc hliftj
  | .tree l α ha hlabel =>
    ha.symm ▸
      sumPacketCore_backgroundRaw_sourceDecomposition C1 C2 hfree hlift E E1
        l sign j α word direction H (Stree l α hlabel)
        (hD l α hlabel) (hD1 l α hlabel) (hsub l α hlabel)
        hdom hliftc hliftj

private theorem sourceDecomposition_count_eq
    {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {a a' : PacketAtom C} (h : a' = a)
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j a' word direction H) :
    (h ▸ D).count = D.count := by
  cases h
  rfl

private theorem sourceDecomposition_source_eq
    {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {a a' : PacketAtom C} (h : a' = a)
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j a' word direction H)
    (q : Fin (h ▸ D).count) :
    (h ▸ D).source q =
      D.source (Fin.cast (sourceDecomposition_count_eq E h D) q) := by
  cases h
  rfl

/-- The packaged source list is no longer than a common bound on the three
input lists. Source: `03-separation.tex:174–205`. -/
theorem sumPacketCore_requested_sourceDecomposition_count
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (sumPacketCore C1 C2 hfree hlift))
    (hobj : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j)
    (Sback : ∀ l, SourceDecomposition E1 sign j (.background sign j l)
      word direction H)
    (Stree : ∀ l α, RequestedBackgroundLabel R sign j α l →
      SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
        word direction H)
    (hD : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hmain : ∀ α, T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hsub : ∀ l α, RequestedBackgroundLabel R sign j α l →
      (T.geometry.room sign j).domain ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (S1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hlift1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (q : Fin (S2 α hmem).count),
      ∃ (node : Fin m) (earlier : node < j),
        ((S2 α hmem).source q).mechanism = .join node earlier)
    {N : ℕ}
    (hback : ∀ l, (Sback l).count ≤ N)
    (htree : ∀ l α (hlabel : RequestedBackgroundLabel R sign j α l),
      (Stree l α hlabel).count ≤ N)
    (hraw : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩),
      (S1 α hmem).count + (S2 α hmem).count ≤ N) :
    (sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).count ≤ N := by
  unfold sumPacketCore_requested_sourceDecomposition
  cases requestedSourceWitness (R := R) (sign := sign) (j := j) hobj with
  | raw α ha hmem =>
    rw [sourceDecomposition_count_eq E ha.symm]
    exact hraw α hmem
  | background l ha =>
    rw [sourceDecomposition_count_eq E ha.symm]
    exact hback l
  | tree l α ha hlabel =>
    rw [sourceDecomposition_count_eq E ha.symm]
    exact htree l α hlabel

/-- A common precision of the three input lists is a precision of the
packaged list. Source: `03-separation.tex:174–205`. -/
theorem sumPacketCore_requested_sourceDecomposition_precision
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (sumPacketCore C1 C2 hfree hlift))
    (hobj : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j)
    (Sback : ∀ l, SourceDecomposition E1 sign j (.background sign j l)
      word direction H)
    (Stree : ∀ l α, RequestedBackgroundLabel R sign j α l →
      SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
        word direction H)
    (hD : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hmain : ∀ α, T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hsub : ∀ l α, RequestedBackgroundLabel R sign j α l →
      (T.geometry.room sign j).domain ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (S1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hlift1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (q : Fin (S2 α hmem).count),
      ∃ (node : Fin m) (earlier : node < j),
        ((S2 α hmem).source q).mechanism = .join node earlier)
    {P : ℝ}
    (hback : ∀ l q, P ≤ ((Sback l).source q).precision)
    (htree : ∀ l α (hlabel : RequestedBackgroundLabel R sign j α l) q,
      P ≤ ((Stree l α hlabel).source q).precision)
    (hraw1 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q,
      P ≤ ((S1 α hmem).source q).precision)
    (hraw2 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q,
      P ≤ ((S2 α hmem).source q).precision)
    (q : Fin (sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).count) :
    P ≤ ((sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).source q).precision := by
  unfold sumPacketCore_requested_sourceDecomposition at q ⊢
  revert q
  cases requestedSourceWitness (R := R) (sign := sign) (j := j) hobj with
  | raw α ha hmem =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact sumPacketCore_raw_sourceDecomposition_of_joins_precision C1 C2 hfree hlift
      E E1 E2 word direction H (hmain α) (S1 α hmem) (S2 α hmem) hdom hliftc
      (hlift1 α hmem) (hlift2 α hmem) (hjoin α hmem) (hraw1 α hmem) (hraw2 α hmem) _
  | background l ha =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact hback l _
  | tree l α ha hlabel =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact htree l α hlabel _

/-- A common cost floor of the three input lists is a cost floor of the
packaged list. Source: `03-separation.tex:174–205`. -/
theorem sumPacketCore_requested_sourceDecomposition_costLower
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (sumPacketCore C1 C2 hfree hlift))
    (hobj : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j)
    (Sback : ∀ l, SourceDecomposition E1 sign j (.background sign j l)
      word direction H)
    (Stree : ∀ l α, RequestedBackgroundLabel R sign j α l →
      SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
        word direction H)
    (hD : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hmain : ∀ α, T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hsub : ∀ l α, RequestedBackgroundLabel R sign j α l →
      (T.geometry.room sign j).domain ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (S1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hlift1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (q : Fin (S2 α hmem).count),
      ∃ (node : Fin m) (earlier : node < j),
        ((S2 α hmem).source q).mechanism = .join node earlier)
    {P : ℝ}
    (hback : ∀ l q, P ≤ ((Sback l).source q).costLower)
    (htree : ∀ l α (hlabel : RequestedBackgroundLabel R sign j α l) q,
      P ≤ ((Stree l α hlabel).source q).costLower)
    (hraw1 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q,
      P ≤ ((S1 α hmem).source q).costLower)
    (hraw2 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q,
      P ≤ ((S2 α hmem).source q).costLower)
    (q : Fin (sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).count) :
    P ≤ ((sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).source q).costLower := by
  unfold sumPacketCore_requested_sourceDecomposition at q ⊢
  revert q
  cases requestedSourceWitness (R := R) (sign := sign) (j := j) hobj with
  | raw α ha hmem =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact sumPacketCore_raw_sourceDecomposition_of_joins_costLower C1 C2 hfree hlift
      E E1 E2 word direction H (hmain α) (S1 α hmem) (S2 α hmem) hdom hliftc
      (hlift1 α hmem) (hlift2 α hmem) (hjoin α hmem) (hraw1 α hmem) (hraw2 α hmem) _
  | background l ha =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact hback l _
  | tree l α ha hlabel =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact htree l α hlabel _

/-- Each prefactor of the packaged list is at most the sum constant.
Source: `03-separation.tex:174–205`; `04-calculus.tex:59–77`. -/
theorem sumPacketCore_requested_sourceDecomposition_prefactor
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (sumPacketCore C1 C2 hfree hlift))
    (hobj : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j)
    (Sback : ∀ l, SourceDecomposition E1 sign j (.background sign j l)
      word direction H)
    (Stree : ∀ l α, RequestedBackgroundLabel R sign j α l →
      SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
        word direction H)
    (hD : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hmain : ∀ α, T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hsub : ∀ l α, RequestedBackgroundLabel R sign j α l →
      (T.geometry.room sign j).domain ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (S1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hlift1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (q : Fin (S2 α hmem).count),
      ∃ (node : Fin m) (earlier : node < j),
        ((S2 α hmem).source q).mechanism = .join node earlier)
    {K1 K2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hback : ∀ l q, ((Sback l).source q).prefactor ≤ K1)
    (htree : ∀ l α (hlabel : RequestedBackgroundLabel R sign j α l) q,
      ((Stree l α hlabel).source q).prefactor ≤ K1)
    (hraw1 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q,
      ((S1 α hmem).source q).prefactor ≤ K1)
    (hraw2 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q,
      ((S2 α hmem).source q).prefactor ≤ K2)
    (q : Fin (sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).count) :
    ((sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).source q).prefactor ≤
      sumOperationConstant K1 K2 := by
  unfold sumPacketCore_requested_sourceDecomposition at q ⊢
  revert q
  cases requestedSourceWitness (R := R) (sign := sign) (j := j) hobj with
  | raw α ha hmem =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact sumPacketCore_raw_sourceDecomposition_of_joins_prefactor C1 C2 hfree hlift
      E E1 E2 word direction H (hmain α) (S1 α hmem) (S2 α hmem) hdom hliftc
      (hlift1 α hmem) (hlift2 α hmem) (hjoin α hmem) hK1 hK2
      (hraw1 α hmem) (hraw2 α hmem) _
  | background l ha =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact (hback l _).trans (sumOperationConstant_ge_left K1 K2 hK2)
  | tree l α ha hlabel =>
    intro q
    rw [sourceDecomposition_source_eq E ha.symm]
    exact (htree l α hlabel _).trans (sumOperationConstant_ge_left K1 K2 hK2)

/-- The sum keeps the join index of a first-summand source mechanism.
A cutoff stays a cutoff. Source: `03-separation.tex:174–204`. -/
theorem sumSourceMechanism_joinIndex
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (j : Fin m) (M : SourceMechanism C1 j) :
    (sumSourceMechanism C1 C2 hfree hlift j M).joinIndex = M.joinIndex := by
  cases M <;> rfl

/-- A join precision room passes to every join term of the concatenated raw
list. Precision and the cost floor copy. A cutoff term of the first list is
not a join. Source: `03-separation.tex:187–204`; `04-calculus.tex:184–205`. -/
theorem sumPacketCore_raw_sourceDecomposition_of_joins_precision_room
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hmem : T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (S1 : SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hlift1 : (E1.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : (E2.raw sign ⟨j.castSucc, α⟩).lift =
      (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ q : Fin S2.count,
      ∃ (node : Fin m) (earlier : node < j),
        (S2.source q).mechanism = .join node earlier)
    {W G : ℝ} (ε : Fin m → ℝ)
    (h1 : ∀ q i, (S1.source q).mechanism.joinIndex = some i →
      W * G * ε i ≤ (S1.source q).precision * (S1.source q).costLower / 2)
    (h2 : ∀ q i, (S2.source q).mechanism.joinIndex = some i →
      W * G * ε i ≤ (S2.source q).precision * (S2.source q).costLower / 2)
    (q : Fin (S1.count + S2.count)) (i : Fin m)
    (hidx :
      ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
          word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source q).mechanism.joinIndex =
        some i) :
    W * G * ε i ≤
      ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
          word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source q).precision *
        ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
          word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source q).costLower / 2 := by
  revert hidx
  refine Fin.addCases ?_ ?_ q
  · intro i0 hidx
    have hidx' : (S1.source i0).mechanism.joinIndex = some i := by
      have hji :
          ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
              word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source
            (Fin.castAdd S2.count i0)).mechanism.joinIndex =
            (S1.source i0).mechanism.joinIndex := by
        rw [rawJoinSource_castAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
          hdom hliftc hlift1 hlift2 hjoin i0]
        change (sumSourceMechanism C1 C2 hfree hlift j (S1.source i0).mechanism).joinIndex =
          (S1.source i0).mechanism.joinIndex
        exact sumSourceMechanism_joinIndex C1 C2 hfree hlift j (S1.source i0).mechanism
      exact hji ▸ hidx
    rw [rawJoinSource_castAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i0]
    exact h1 i0 i hidx'
  · intro i0 hidx
    have hidx' : (S2.source i0).mechanism.joinIndex = some i := by
      have hji :
          ((sumPacketCore_raw_sourceDecomposition_of_joins C1 C2 hfree hlift E E1 E2
              word direction H hmem S1 S2 hdom hliftc hlift1 hlift2 hjoin).source
            (Fin.natAdd S1.count i0)).mechanism.joinIndex =
            some (secondJoinNode (hjoin i0)) := by
        rw [rawJoinSource_natAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
          hdom hliftc hlift1 hlift2 hjoin i0]
        rfl
      have hsome : some (secondJoinNode (hjoin i0)) = some i := hji.symm.trans hidx
      injection hsome with hi
      rw [secondJoin_eq (hjoin i0)]
      exact congrArg some hi
    rw [rawJoinSource_natAdd C1 C2 hfree hlift E E1 E2 word direction H hmem S1 S2
      hdom hliftc hlift1 hlift2 hjoin i0]
    exact h2 i0 i hidx'

/-- A join precision room of each requested input source is a join precision
room of the packaged source. Precision and the cost floor copy, and a join
index is the index of the input term.
Source: `03-separation.tex:187–204`; `04-calculus.tex:184–205`. -/
theorem sumPacketCore_requested_sourceDecomposition_join_precision_room
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (sumPacketCore C1 C2 hfree hlift))
    (hobj : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    (hliftj : E.lift sign j = E1.lift sign j)
    (Sback : ∀ l, SourceDecomposition E1 sign j (.background sign j l)
      word direction H)
    (Stree : ∀ l α, RequestedBackgroundLabel R sign j α l →
      SourceDecomposition E1 sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
        word direction H)
    (hD : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hD1 : ∀ l α, RequestedBackgroundLabel R sign j α l →
      IsOpen (E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hmain : ∀ α, T.mainRegion R H sign j α ⊆ E.domain sign ⟨j.castSucc, α⟩)
    (hsub : ∀ l α, RequestedBackgroundLabel R sign j α l →
      (T.geometry.room sign j).domain ⊆
        E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (S1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E1 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (S2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      SourceDecomposition E2 sign j (.raw sign ⟨j.castSucc, α⟩) word direction H)
    (hlift1 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E1.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hlift2 : ∀ α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (E2.raw sign ⟨j.castSucc, α⟩).lift = (E.raw sign ⟨j.castSucc, α⟩).lift)
    (hjoin : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (q : Fin (S2 α hmem).count),
      ∃ (node : Fin m) (earlier : node < j),
        ((S2 α hmem).source q).mechanism = .join node earlier)
    {W G : ℝ} (ε : Fin m → ℝ)
    (hback : ∀ l q i, ((Sback l).source q).mechanism.joinIndex = some i →
      W * G * ε i ≤ ((Sback l).source q).precision * ((Sback l).source q).costLower / 2)
    (htree : ∀ l α (hlabel : RequestedBackgroundLabel R sign j α l) q i,
      ((Stree l α hlabel).source q).mechanism.joinIndex = some i →
        W * G * ε i ≤ ((Stree l α hlabel).source q).precision *
          ((Stree l α hlabel).source q).costLower / 2)
    (hraw1 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q i,
      ((S1 α hmem).source q).mechanism.joinIndex = some i →
        W * G * ε i ≤ ((S1 α hmem).source q).precision *
          ((S1 α hmem).source q).costLower / 2)
    (hraw2 : ∀ α (hmem : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) q i,
      ((S2 α hmem).source q).mechanism.joinIndex = some i →
        W * G * ε i ≤ ((S2 α hmem).source q).precision *
          ((S2 α hmem).source q).costLower / 2)
    (q : Fin (sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
        sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
        hmain hsub S1 S2 hlift1 hlift2 hjoin).count)
    (i : Fin m)
    (hidx :
      ((sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
          sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
          hmain hsub S1 S2 hlift1 hlift2 hjoin).source q).mechanism.joinIndex = some i) :
    W * G * ε i ≤
      ((sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
          sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
          hmain hsub S1 S2 hlift1 hlift2 hjoin).source q).precision *
        ((sumPacketCore_requested_sourceDecomposition C1 C2 hfree hlift E E1 E2
          sign j a hobj word direction H hdom hliftc hliftj Sback Stree hD hD1
          hmain hsub S1 S2 hlift1 hlift2 hjoin).source q).costLower / 2 := by
  unfold sumPacketCore_requested_sourceDecomposition at q hidx ⊢
  revert q hidx
  cases requestedSourceWitness (R := R) (sign := sign) (j := j) hobj with
  | raw α ha hmem =>
    intro q hidx
    rw [sourceDecomposition_source_eq E ha.symm] at hidx ⊢
    exact sumPacketCore_raw_sourceDecomposition_of_joins_precision_room C1 C2 hfree hlift
      E E1 E2 word direction H (hmain α) (S1 α hmem) (S2 α hmem) hdom hliftc
      (hlift1 α hmem) (hlift2 α hmem) (hjoin α hmem) ε (hraw1 α hmem) (hraw2 α hmem)
      _ i hidx
  | background l ha =>
    intro q hidx
    rw [sourceDecomposition_source_eq E ha.symm] at hidx ⊢
    let D := sumPacketCore_background_sourceDecomposition C1 C2 hfree hlift E E1
      sign j l word direction H (Sback l) hdom hliftc hliftj
    let q' : Fin (Sback l).count := Fin.cast (sourceDecomposition_count_eq E ha.symm D) q
    change W * G * ε i ≤
      ((Sback l).source q').precision * ((Sback l).source q').costLower / 2
    apply hback l q' i
    change (sumSourceMechanism C1 C2 hfree hlift j ((Sback l).source q').mechanism).joinIndex =
      some i at hidx
    rwa [sumSourceMechanism_joinIndex C1 C2 hfree hlift j ((Sback l).source q').mechanism] at hidx
  | tree l α ha hlabel =>
    intro q hidx
    rw [sourceDecomposition_source_eq E ha.symm] at hidx ⊢
    let D := sumPacketCore_backgroundRaw_sourceDecomposition C1 C2 hfree hlift E E1
      l sign j α word direction H (Stree l α hlabel) (hD l α hlabel) (hD1 l α hlabel)
      (hsub l α hlabel) hdom hliftc hliftj
    let q' : Fin (Stree l α hlabel).count :=
      Fin.cast (sourceDecomposition_count_eq E ha.symm D) q
    change W * G * ε i ≤
      ((Stree l α hlabel).source q').precision * ((Stree l α hlabel).source q').costLower / 2
    apply htree l α hlabel q' i
    change (sumSourceMechanism C1 C2 hfree hlift j
      ((Stree l α hlabel).source q').mechanism).joinIndex = some i at hidx
    rwa [sumSourceMechanism_joinIndex C1 C2 hfree hlift j
      ((Stree l α hlabel).source q').mechanism] at hidx

/-- A background-tree growth bound of the first summand enlarges to the sum
constant. The jet copies, so the bound does not pick up a second logarithm.
Source: `04-calculus.tex:245–277`. -/
theorem sumPacketCore_backgroundRaw_growth_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) {z : ℂ}
    (hz : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k)))
    {K1 K2 S Exc : ℝ} (hK2 : 0 ≤ K2) (hS : 0 ≤ S) (hExc : 0 ≤ Exc)
    (h1 : logPlusNorm ((E1.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * S + K1 * Exc) :
    logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      sumOperationConstant K1 K2 * S + sumOperationConstant K1 K2 * Exc :=
  logPlusNorm_bound_mono
    (sumPacketCore_backgroundRaw_bound C1 C2 hfree hlift E E1 l sign j α hz hz1
      hliftj word h1)
    (sumOperationConstant_ge_left K1 K2 hK2) hS hExc

/-- A background-tree side bound of the first summand enlarges to the sum
constant. The scale factor is nonnegative. Source: `04-calculus.tex:245–277`. -/
theorem sumPacketCore_backgroundRaw_side_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) {z : ℂ}
    (hz : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hz1 : z ∈ E1.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k)))
    {K1 K2 S : ℝ} (hK2 : 0 ≤ K2) (hS : 0 ≤ S)
    (h1 : logPlusNorm ((E1.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      K1 * S) :
    logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      sumOperationConstant K1 K2 * S :=
  (sumPacketCore_backgroundRaw_bound C1 C2 hfree hlift E E1 l sign j α hz hz1
      hliftj word h1).trans
    (mul_le_mul_of_nonneg_right (sumOperationConstant_ge_left K1 K2 hK2) hS)

/-- A copied source prefactor enlarges to the sum constant.
Source: `03-separation.tex:174–205`; `04-calculus.tex:59–77`. -/
theorem sumPacketSource_prefactor_at_sumConstant
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (hdom : ∀ c, E.cutoffDomain c = E1.cutoffDomain c)
    (hliftc : ∀ c, (E.cutoff c).lift = (E1.cutoff c).lift)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E1 sign j H)
    {K1 K2 : ℝ} (hK2 : 0 ≤ K2) (hpref : S.prefactor ≤ K1) :
    (sumPacketSource C1 C2 hfree hlift E E1 hdom hliftc S).prefactor ≤
      sumOperationConstant K1 K2 := by
  change S.prefactor ≤ sumOperationConstant K1 K2
  exact hpref.trans (sumOperationConstant_ge_left K1 K2 hK2)

/-- The logarithmic norm of a raw jet of the sum is at most `log 2` above
the larger input jet. Source: `03-separation.tex:187–190`;
`04-calculus.tex:184–196`. -/
theorem sumPacketCore_raw_logPlusNorm
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (hz : z ∈ E.domain sign α) (hz1 : z ∈ E1.domain sign α) (hz2 : z ∈ E2.domain sign α)
    (hlift1 : (E1.raw sign α).lift = (E.raw sign α).lift)
    (hlift2 : (E2.raw sign α).lift = (E.raw sign α).lift)
    (word : List (ComplexDerivativeSlot (n + k))) :
    logPlusNorm ((E.raw sign α).jet word z) ≤
      Real.log 2 +
        max (logPlusNorm ((E1.raw sign α).jet word z))
          (logPlusNorm ((E2.raw sign α).jet word z)) := by
  rw [sumPacketCore_raw_jet_add C1 C2 hfree hlift E E1 E2 sign α hz hz1 hz2
    hlift1 hlift2 word]
  exact logPlusNorm_add _ _

/-- Two raw loss bounds pass to the sum once the common cost is at least one.
The additive `log 2` is absorbed by that cost. This is one jet at one point.
Source: `03-separation.tex:187–190`; `04-calculus.tex:184–196`. -/
theorem sumPacketCore_raw_loss
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (hz : z ∈ E.domain sign α) (hz1 : z ∈ E1.domain sign α) (hz2 : z ∈ E2.domain sign α)
    (hlift1 : (E1.raw sign α).lift = (E.raw sign α).lift)
    (hlift2 : (E2.raw sign α).lift = (E.raw sign α).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    {L1 L2 c : ℝ} (hc : (1 : ℝ) ≤ c)
    (h1 : logPlusNorm ((E1.raw sign α).jet word z) ≤ L1 * c)
    (h2 : logPlusNorm ((E2.raw sign α).jet word z) ≤ L2 * c) :
    logPlusNorm ((E.raw sign α).jet word z) ≤ (max L1 L2 + Real.log 2) * c := by
  have hKL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hmax :
      max (logPlusNorm ((E1.raw sign α).jet word z))
        (logPlusNorm ((E2.raw sign α).jet word z)) ≤ max L1 L2 * c :=
    max_le
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_left L1 L2) hc0))
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_right L1 L2) hc0))
  have habs : Real.log 2 + max L1 L2 * c ≤ (max L1 L2 + Real.log 2) * c := by
    have hmul : Real.log 2 * 1 ≤ Real.log 2 * c := mul_le_mul_of_nonneg_left hc hKL
    have hL : Real.log 2 + max L1 L2 * c = Real.log 2 * 1 + max L1 L2 * c := by ring
    have hR : (max L1 L2 + Real.log 2) * c = max L1 L2 * c + Real.log 2 * c := by ring
    rw [hL, hR]
    linarith [hmul]
  calc
    logPlusNorm ((E.raw sign α).jet word z) ≤
        Real.log 2 +
          max (logPlusNorm ((E1.raw sign α).jet word z))
            (logPlusNorm ((E2.raw sign α).jet word z)) :=
      sumPacketCore_raw_logPlusNorm C1 C2 hfree hlift E E1 E2 sign α hz hz1 hz2
        hlift1 hlift2 word
    _ ≤ Real.log 2 + max L1 L2 * c := add_le_add_right hmax (Real.log 2)
    _ ≤ (max L1 L2 + Real.log 2) * c := habs

/-- A background loss of the first summand is a background loss of the sum.
The jet copies, so the bound does not pick up `log 2`.
Source: `03-separation.tex:187–190`; `04-calculus.tex:184–205`. -/
theorem sumPacketCore_background_loss
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hliftj : E.lift sign j = E1.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) {B : ℝ}
    (h1 : logPlusNorm ((E1.background sign j l).jet word z) ≤ B) :
    logPlusNorm ((E.background sign j l).jet word z) ≤ B := by
  rw [sumPacketCore_background_jet C1 C2 hfree hlift E E1 sign j l hz hliftj word]
  exact h1

/-- A cutoff loss of the first summand is a cutoff loss of the sum.
The jet copies at the shared cutoff tag. Source: `03-separation.tex:187–190`;
`04-calculus.tex:184–205`. -/
theorem sumPacketCore_cutoff_loss
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T)
    (E1 : PacketEvaluation C1 T)
    (c : (sumPacketCore C1 C2 hfree hlift).Cutoff) {z : ℂ}
    (hz : z ∈ E.cutoffDomain c) (hz1 : z ∈ E1.cutoffDomain c)
    (hliftc : (E.cutoff c).lift = (E1.cutoff c).lift)
    (word : List (ComplexDerivativeSlot (n + k))) {B : ℝ}
    (h1 : logPlusNorm ((E1.cutoff c).jet word z) ≤ B) :
    logPlusNorm ((E.cutoff c).jet word z) ≤ B := by
  rw [sumPacketCore_cutoff_jet C1 C2 hfree hlift E E1 c hz hz1 hliftc word]
  exact h1

#print axioms sumLifted_logPlusNorm
#print axioms logPlusNorm_growth_absorb
#print axioms logPlusNorm_growth_absorb_max
#print axioms bandScale_re_ge_one
#print axioms sumEvaluation_logPlusNorm
#print axioms logPlusNorm_envelope_absorb
#print axioms sumEvaluation_growth
#print axioms summand_jet_eq_left
#print axioms summand_jet_eq_right
#print axioms sumEvaluation_growth_of_inputs
#print axioms enteringExceptional_nonneg
#print axioms sameLift_jet_eq
#print axioms sumPacketCore_raw_growth
#print axioms sumPacketCore_raw_bound
#print axioms sumPacketCore_raw_side
#print axioms sumPacketCore_raw_growth_of_domination
#print axioms sumPacketCore_backgroundRaw_bound
#print axioms sumPacketCore_background_jet
#print axioms sumPacketCore_logarithm_jet
#print axioms sumPacketCore_backgroundRaw_jet
#print axioms sumPacketCore_cutoff_jet
#print axioms sumPacketCore_safeColumn
#print axioms sumPacketCore_raw_jet_add
#print axioms sumPacketCore_transitionRemainder
#print axioms transition_eval_add
#print axioms transition_eval_contDiffOn
#print axioms transition_jet_add
#print axioms sumRaw_transition_eval_add
#print axioms sumRaw_transition_jet_add
#print axioms sumFormulaTransition_jet_add
#print axioms transition_jet_of_agree
#print axioms sumFormulaTransition_jet_eq_left
#print axioms sumFormulaTransition_jet_norm_left
#print axioms sumFormulaTransition_jet_eq_cores
#print axioms sumFormulaTransition_jet_norm_cores
#print axioms sumFormulaTransition_jet_exp_cores
#print axioms sumPrefixTransition_fringe_exp_cores
#print axioms sumUniformTransition
#print axioms sumOperationConstant
#print axioms sumOperationConstant_ge_transition
#print axioms sumOperationConstant_ge_growth
#print axioms sumOperationConstant_pos
#print axioms sumOperationConstant_ge_left
#print axioms uniformTransition_mono
#print axioms sumUniformTransition_at_sumConstant
#print axioms logPlusNorm_bound_mono
#print axioms sumPacketCore_raw_growth_at_sumConstant
#print axioms sumPacketCore_raw_side_at_sumConstant
#print axioms safeColumn_mono
#print axioms sumPacketCore_safeColumn_at_sumConstant
#print axioms sumPacketCore_background_join_at_sumConstant
#print axioms sumPacketCore_background_fringe_at_sumConstant
#print axioms sumPacketCore_backgroundRaw_growth_at_sumConstant
#print axioms sumPacketCore_backgroundRaw_side_at_sumConstant
#print axioms sumPacketSource_prefactor_at_sumConstant
#print axioms sumPacketCore_background_join_word
#print axioms sumPacketCore_background_fringe_word
#print axioms sumPacketCore_background_join_word_at_sumConstant
#print axioms sumPacketCore_background_fringe_word_at_sumConstant
#print axioms transitionFormula_jet_eq_remainder
#print axioms sumPacketCore_transitionFormula_jet
#print axioms sumPacketCore_transitionFormula_norm
#print axioms sumPacketCore_background_join
#print axioms sumPacketCore_background_fringe
#print axioms evaluation_jet_differentiableAt
#print axioms packetInput_differentiableAt
#print axioms sumPacketCore_raw_jet_nhds
#print axioms sumPacketCore_raw_liftedDefect
#print axioms sumPacketCore_raw_liftedDefect_on_room
#print axioms bandRoom_domain_open
#print axioms sameLift_jet_nhds
#print axioms sameLift_liftedDefect
#print axioms sumPacketCore_background_liftedDefect
#print axioms sumPacketCore_logarithm_liftedDefect
#print axioms sameLift_jet_nhds_of_opens
#print axioms sameLift_liftedDefect_of_opens
#print axioms sumPacketCore_cutoff_liftedDefect
#print axioms sumPacketCore_backgroundRaw_liftedDefect
#print axioms sumSourceMechanism
#print axioms sumSourceMechanism_baseline
#print axioms sumSourceMechanism_region
#print axioms sumPacketSource
#print axioms sumPacketCore_background_sourceDecomposition
#print axioms sumPacketCore_logarithm_sourceDecomposition
#print axioms sumPacketCore_cutoff_sourceDecomposition
#print axioms sumPacketCore_backgroundRaw_sourceDecomposition
#print axioms transitionFormulaDomain
#print axioms transitionFormulaEvaluation
#print axioms transitionFormulaEvaluation_jet_eq_remainder
#print axioms sumPrefixTransitionFormulaEvaluation
#print axioms sumPrefixTransition_jet_eq_remainder
#print axioms packetEvaluation_absentChild_jet
#print axioms packetEvaluation_absentChild_jet_word
#print axioms absentChild_weightedTerm_jet
#print axioms transition_weightedTerm_jet_absent
#print axioms transitionFormula_jet_drop_absent
#print axioms sumPrefixTransition_jet_eq_left
#print axioms sumPrefixTransition_jet_eq_right
#print axioms sumPrefixTransition_remainder_add
#print axioms formulaEvaluation_jet_agree
#print axioms formulaEvaluation_restrict
#print axioms formulaEvaluation_restrict_jet
#print axioms transitionFormulaEvaluation_restrict
#print axioms transitionFormulaEvaluation_restrict_jet_eq_remainder
#print axioms fringe_subset_transitionFormulaDomain
#print axioms transitionFormulaEvaluation_on_fringe
#print axioms transitionFormulaEvaluation_on_fringe_jet_eq_remainder
#print axioms transitionFormulaEvaluation_on_fringe_jet
#print axioms backgroundTransitionFormulaDomain
#print axioms backgroundTransitionFormulaEvaluation
#print axioms fringe_subset_backgroundTransitionFormulaDomain
#print axioms backgroundTransitionFormulaEvaluation_on_fringe
#print axioms backgroundTransitionFormula_jet_eq
#print axioms sumPacketCore_backgroundTransition_jet
#print axioms sumPacketCore_backgroundTransition_jet_word
#print axioms sumPacketCore_backgroundTransition_norm_at_sumConstant
#print axioms sumPacketCore_backgroundTransition_norm_word_at_sumConstant
#print axioms sumUniformBackgroundTransition
#print axioms normalizationFormulaEvaluation
#print axioms normalizationFormula_jet_eq
#print axioms sumPacketCore_normalization_jet
#print axioms sumPacketCore_normalization_loss
#print axioms sumJoinSource
#print axioms sumPacketCore_raw_sourceDecomposition_of_joins
#print axioms sumPacketCore_raw_sourceDecomposition_of_joins_count
#print axioms sumPacketCore_raw_sourceDecomposition_of_joins_precision
#print axioms sumPacketCore_raw_sourceDecomposition_of_joins_costLower
#print axioms sumPacketCore_raw_sourceDecomposition_of_joins_prefactor
#print axioms sumPacketCore_requested_sourceDecomposition
#print axioms sumPacketCore_requested_sourceDecomposition_count
#print axioms sumPacketCore_requested_sourceDecomposition_precision
#print axioms sumPacketCore_requested_sourceDecomposition_costLower
#print axioms sumPacketCore_requested_sourceDecomposition_prefactor
#print axioms sumSourceMechanism_joinIndex
#print axioms sumPacketCore_raw_sourceDecomposition_of_joins_precision_room
#print axioms sumPacketCore_requested_sourceDecomposition_join_precision_room
#print axioms backgroundRaw_child_lift
#print axioms backgroundRaw_child_lift_of_next
#print axioms sumPacketCore_backgroundTruncation
#print axioms sumPrefixTransition_fringe_jet_eq_left
#print axioms sumPrefixTransition_fringe_jet_eq_right
#print axioms sumPrefixTransition_fringe_jet_of_left
#print axioms sumPrefixTransition_fringe_jet_of_right
#print axioms sumPrefixTransition_fringe_norm_of_left
#print axioms sumPrefixTransition_fringe_norm_of_right
#print axioms sumPrefixTransitionFormulaEvaluation_restrict
#print axioms sumPrefixTransition_restrict_norm
#print axioms sumPrefixTransitionFormulaEvaluation_on_fringe
#print axioms sumPrefixTransition_fringe_jet_eq_remainder
#print axioms sumPrefixTransition_fringe_norm
#print axioms sumPacketCore_raw_logPlusNorm
#print axioms sumPacketCore_raw_loss
#print axioms sumPacketCore_background_loss
#print axioms sumPacketCore_cutoff_loss

/-- Two evaluations at one tag cover the sum on the intersection of their
domains, and the jets add. Source: `04-calculus.tex:184–196`. -/
theorem sumLifted_represented {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g1 D1 input) (E2 : LiftedEvaluation g2 D2 input)
    (hlift : E1.lift = E2.lift) :
    ∀ z ∈ D1 ∩ D2, ∃ (W : Set ℂ) (r : (sumLifted g1 g2).Representative),
      IsOpen W ∧ z ∈ W ∧ (sumLifted g1 g2).tag r = E1.lift ∧
        ∀ w ∈ W ∩ (D1 ∩ D2),
          input w ∈ (sumLifted g1 g2).domain r ∧
            ∀ word : List (ComplexDerivativeSlot d),
              E1.jet word w + E2.jet word w =
                complexIndependentJet word ((sumLifted g1 g2).value r) (input w) := by
  intro z hz
  obtain ⟨W1, r1, hW1, hzW1, htag1, hlocal1⟩ := E1.locally_represented z hz.1
  obtain ⟨W2, r2, hW2, hzW2, htag2, hlocal2⟩ := E2.locally_represented z hz.2
  have htag : g1.tag r1 = g2.tag r2 := htag1.trans (hlift.trans htag2.symm)
  refine ⟨W1 ∩ W2, ⟨r1, r2, htag⟩, hW1.inter hW2, ⟨hzW1, hzW2⟩, ?_, ?_⟩
  · simpa [sumLifted] using htag1
  · intro w hw
    have h1 := hlocal1 w ⟨hw.1.1, hw.2.1⟩
    have h2 := hlocal2 w ⟨hw.1.2, hw.2.2⟩
    have hdom : input w ∈ (sumLifted g1 g2).domain ⟨r1, r2, htag⟩ := by
      simpa [sumLifted] using And.intro h1.1 h2.1
    refine ⟨hdom, ?_⟩
    intro word
    rw [h1.2 word, h2.2 word]
    exact (sumLifted_jet ⟨r1, r2, htag⟩ word hdom).symm

/-- The sum of two evaluations, on the intersection of their domains.
Source: `04-calculus.tex:184–196`. -/
def sumLiftedEvaluation {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g1 D1 input) (E2 : LiftedEvaluation g2 D2 input)
    (hlift : E1.lift = E2.lift) :
    LiftedEvaluation (sumLifted g1 g2) (D1 ∩ D2) input where
  lift := E1.lift
  jet := fun word z => E1.jet word z + E2.jet word z
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hlocal⟩ := sumLifted_represented E1 E2 hlift z hz
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    obtain ⟨hdom, hjet⟩ := hlocal w hw
    exact ⟨hdom, hjet⟩

theorem sumLiftedEvaluation_lift {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g1 D1 input) (E2 : LiftedEvaluation g2 D2 input)
    (hlift : E1.lift = E2.lift) :
    (sumLiftedEvaluation E1 E2 hlift).lift = E1.lift :=
  rfl

theorem sumLiftedEvaluation_jet {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {D1 D2 : Set ℂ} {input : ℂ → ComplexSpace d}
    (E1 : LiftedEvaluation g1 D1 input) (E2 : LiftedEvaluation g2 D2 input)
    (hlift : E1.lift = E2.lift) (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (sumLiftedEvaluation E1 E2 hlift).jet word z =
      E1.jet word z + E2.jet word z :=
  rfl

/-- Two evaluations of one test, with equal raw lifts, give an evaluation of
the sum. Raw domains are the intersections. Background, logarithm, cutoff,
and background raw copy from the first summand.
Source: `04-calculus.tex:184–205`. -/
def sumPacketCore_evaluation (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift) :
    PacketEvaluation (sumPacketCore C1 C2 hfree hlift) T where
  domain := fun sign α => E1.domain sign α ∩ E2.domain sign α
  domain_open := fun sign α => (E1.domain_open sign α).inter (E2.domain_open sign α)
  raw := fun sign α =>
    sumLiftedEvaluation (E1.raw sign α) (E2.raw sign α) (hraw sign α).symm
  coverageThreshold := ⟨E1.coverageThreshold.comparisons ++ E2.coverageThreshold.comparisons⟩
  coverage_ready := by
    filter_upwards [E1.coverage_ready, E2.coverage_ready] with u hu hv
    intro e he
    exact (List.mem_append.mp he).elim (hu e) (hv e)
  requested_band := by
    intro sign j α hmem z hz
    exact ⟨E1.requested_band sign j α hmem
      ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩,
      E2.requested_band sign j α hmem
        ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_right _ he)⟩⟩
  lift := E1.lift
  root_lifts := E1.root_lifts
  raw_lift := E1.raw_lift
  background := E1.background
  logarithm := E1.logarithm
  background_lift := E1.background_lift
  logarithm_lift := E1.logarithm_lift
  background_identity := E1.background_identity
  logarithm_identity := E1.logarithm_identity
  backgroundRawDomain := E1.backgroundRawDomain
  backgroundRawDomain_open := E1.backgroundRawDomain_open
  backgroundRaw := E1.backgroundRaw
  backgroundRaw_lift := E1.backgroundRaw_lift
  terminalLift := E1.terminalLift
  raw_terminal_lift := E1.raw_terminal_lift
  backgroundRaw_terminal_lift := E1.backgroundRaw_terminal_lift
  background_zero_prefix := E1.background_zero_prefix
  background_zero_value := E1.background_zero_value
  requested_domains := by
    intro u hu ho
    have h1 := E1.requested_domains u hu ho
    have h2 := E2.requested_domains u hu ho
    cases hnode : u.backgroundNode with
    | none =>
      simp only [hnode] at h1 h2 ⊢
      intro z hz
      exact ⟨h1 ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩,
        h2 ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_right _ he)⟩⟩
    | some _ =>
      simp only [hnode] at h1 ⊢
      intro z hz
      exact h1 ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩
  cutoffDomain := E1.cutoffDomain
  cutoff := E1.cutoff

theorem sumPacketCore_evaluation_lift (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift) :
    (sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw).lift = E1.lift :=
  rfl

theorem sumPacketCore_evaluation_domain (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift)
    (sign : Bool) (α : PacketLabel m) :
    (sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw).domain sign α =
      E1.domain sign α ∩ E2.domain sign α :=
  rfl

theorem sumPacketCore_evaluation_raw_jet (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) :
    ((sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw).raw sign α).jet word z =
      (E1.raw sign α).jet word z + (E2.raw sign α).jet word z :=
  sumLiftedEvaluation_jet (E1.raw sign α) (E2.raw sign α) (hraw sign α).symm word z

/-- Anchor tests of the first core remain anchor tests of the sum once each
test also has an evaluation of the second core at the same raw tag,
the secondary family has a common comparison threshold for those raws, and
every anchor lies in the second real domain. The family, the subsequence,
and the far comparisons stay the first tests'.
Source: `04-calculus.tex:184–205`; `02-flags.tex:288–350`. -/
def sumPacketCore_anchorTests
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (R : PacketRequest m n k b)
    (T : PacketTargets C1 R)
    (hsub : ∀ q, T.point q ∈ C2.realDomain)
    (expressions : List (RateExpression m))
    (A : IndependentAnchorTests T expressions)
    (E2 : ∀ q, PacketEvaluation C2 (A.family.test q))
    (covered : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q (z : ℂ), (A.family.test q).InWindow H z.re →
        ∀ sign α, (A.family.test q).MainDemandAt R sign α z → z ∈ (E2 q).domain sign α)
    (hraw : ∀ q sign α, ((E2 q).raw sign α).lift = ((A.evaluation q).raw sign α).lift) :
    IndependentAnchorTests
      (sumPacketCore_targets C1 C2 hfree hlift R T hsub) expressions where
  subsequence := A.subsequence
  strictMono := A.strictMono
  family := A.family
  evaluation := fun q =>
    sumPacketCore_evaluation C1 C2 hfree hlift (A.evaluation q) (E2 q) (hraw q)
  comparisons := A.comparisons
  coverage := by
    obtain ⟨H₁, c₁, h₁⟩ := A.coverage
    obtain ⟨H₂, c₂, h₂⟩ := covered
    refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
    · exact fun e he => (List.mem_append.mp he).elim (c₁ e) (c₂ e)
    · intro q z hw
      have left := h₁ q z ⟨hw.1, fun e he => hw.2 e (List.mem_append_left _ he)⟩
      have right := h₂ q z ⟨hw.1, fun e he => hw.2 e (List.mem_append_right _ he)⟩
      exact ⟨fun sign α hd => ⟨left.1 sign α hd, right sign α hd⟩, left.2⟩
  anchor_input := A.anchor_input
  anchor_room := A.anchor_room
  anchor_lift := A.anchor_lift
  anchors_far := A.anchors_far
  threshold_clockFree := A.threshold_clockFree

/-- Values of a summed representative agree near a point once each summand's
values agree there. The two tags may differ.
Source: `04-calculus.tex:184–196,223–241`. -/
theorem sumLifted_value_eventuallyEq {d : ℕ} {g1 g2 : LiftedFunction Tag d}
    {lift lift' : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (sumLifted g1 g2) lift x)
    (r' : RepresentativeAt (sumLifted g1 g2) lift' x)
    (h1 : g1.value r.representative.left =ᶠ[𝓝 x] g1.value r'.representative.left)
    (h2 : g2.value r.representative.right =ᶠ[𝓝 x] g2.value r'.representative.right) :
    (sumLifted g1 g2).value r.representative =ᶠ[𝓝 x]
      (sumLifted g1 g2).value r'.representative := by
  filter_upwards [h1, h2] with y hy1 hy2
  change g1.value r.representative.left y + g2.value r.representative.right y =
    g1.value r'.representative.left y + g2.value r'.representative.right y
  rw [hy1, hy2]

/-- A raw value of the sum agrees near a point once each input raw value
agrees there. Source: `04-calculus.tex:184–196,223–241`. -/
theorem sumPacketCore_raw_value_eventuallyEq
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (α : PacketLabel m) {lift lift' : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α) lift x)
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α) lift' x)
    (h1 : (C1.raw sign α).value r.representative.left =ᶠ[𝓝 x]
      (C1.raw sign α).value r'.representative.left)
    (h2 : (C2.raw sign α).value r.representative.right =ᶠ[𝓝 x]
      (C2.raw sign α).value r'.representative.right) :
    ((sumPacketCore C1 C2 hfree hlift).raw sign α).value r.representative =ᶠ[𝓝 x]
      ((sumPacketCore C1 C2 hfree hlift).raw sign α).value r'.representative :=
  sumLifted_value_eventuallyEq r r' h1 h2

/-- A background atom of the sum is the first summand's background.
Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_background_atom_function
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (j l : Fin m) :
    (PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l).function =
      (PacketAtom.background (C := C1) sign j l).function :=
  rfl

/-- A logarithm atom of the sum is the first summand's logarithm.
Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_logarithm_atom_function
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (j l : Fin m) :
    (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j l).function =
      (PacketAtom.logarithm (C := C1) sign j l).function :=
  rfl

/-- A cutoff atom of the sum is the first summand's cutoff.
Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_cutoff_atom_function
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (c : C1.Cutoff) :
    (PacketAtom.cutoff (C := sumPacketCore C1 C2 hfree hlift) c).function =
      (PacketAtom.cutoff (C := C1) c).function :=
  rfl

/-- A background-raw atom of the sum is the first summand's background raw.
Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_backgroundRaw_atom_function
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (node : Fin m) (sign : Bool) (label : PacketLabel m) :
    (PacketAtom.backgroundRaw (C := sumPacketCore C1 C2 hfree hlift) node sign label).function =
      (PacketAtom.backgroundRaw (C := C1) node sign label).function :=
  rfl

/-- The constructed sum evaluation reads the first evaluation on a copied atom.
Source: `04-calculus.tex:141–158,184–205`. -/
theorem sumPacketCore_evaluation_background_atom
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift)
    (sign : Bool) (j l : Fin m) :
    (PacketAtom.background (C := sumPacketCore C1 C2 hfree hlift) sign j l).evaluation
        (sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw) =
      (PacketAtom.background (C := C1) sign j l).evaluation E1 :=
  rfl

theorem sumPacketCore_evaluation_logarithm_atom
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift)
    (sign : Bool) (j l : Fin m) :
    (PacketAtom.logarithm (C := sumPacketCore C1 C2 hfree hlift) sign j l).evaluation
        (sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw) =
      (PacketAtom.logarithm (C := C1) sign j l).evaluation E1 :=
  rfl

theorem sumPacketCore_evaluation_cutoff_atom
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift)
    (c : C1.Cutoff) :
    (PacketAtom.cutoff (C := sumPacketCore C1 C2 hfree hlift) c).evaluation
        (sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw) =
      (PacketAtom.cutoff (C := C1) c).evaluation E1 :=
  rfl

theorem sumPacketCore_evaluation_backgroundRaw_atom
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E1 : PacketEvaluation C1 T) (E2 : PacketEvaluation C2 T)
    (hraw : ∀ sign α, (E2.raw sign α).lift = (E1.raw sign α).lift)
    (node : Fin m) (sign : Bool) (label : PacketLabel m) :
    (PacketAtom.backgroundRaw (C := sumPacketCore C1 C2 hfree hlift) node sign label).evaluation
        (sumPacketCore_evaluation C1 C2 hfree hlift E1 E2 hraw) =
      (PacketAtom.backgroundRaw (C := C1) node sign label).evaluation E1 :=
  rfl

/-- Jet-equivalent tests read the same independent input.
Source: `04-calculus.tex:223–229`. -/
theorem testsJetEquivalent_input
    {R R' : PacketRequest m n k b} {order : ℕ}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} {z : ℂ}
    (h : TestsJetEquivalent order T U z) :
    T.input z = U.input z := by
  obtain ⟨hfree, hvalue, _⟩ := h
  unfold PacketTest.input
  rw [hfree, hvalue]

/-- A request cast preserves the family's threshold.
Source: `04-calculus.tex:46–58`. -/
theorem controlledPacketTests_threshold_cast
    {R S : PacketRequest m n k b} {ι : Type}
    (h : R = S) (A : ControlledPacketTests F b R ι) :
    (h ▸ A).threshold = A.threshold := by
  cases h
  rfl

/-- A request cast preserves each test input.
Source: `04-calculus.tex:223–229`. -/
theorem controlledPacketTests_input_cast
    {R S : PacketRequest m n k b} {ι : Type}
    (h : R = S) (A : ControlledPacketTests F b R ι) (i : ι) (z : ℂ) :
    ((h ▸ A).test i).input z = (A.test i).input z := by
  cases h
  rfl

/-- A request cast preserves each test path.
Source: `04-calculus.tex:223–229`. -/
theorem controlledPacketTests_path_cast
    {R S : PacketRequest m n k b} {ι : Type}
    (h : R = S) (A : ControlledPacketTests F b R ι) (i : ι) :
    ((h ▸ A).test i).path = (A.test i).path := by
  cases h
  rfl

/-- Request casts preserve ordinary-domain membership at real samples.
Source: 04-calculus.tex:223–229. -/
theorem controlledPacketTests_real_domain_cast
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} {ι : Type}
    (h : R = R') (A : ControlledPacketTests F b R ι) (i : ι) (z : ℂ)
    (hz : (z.re : ℂ) ∈ (A.test i).ordinary.domain) :
    (z.re : ℂ) ∈ ((h ▸ A).test i).ordinary.domain := by
  cases h
  exact hz

/-- Jet equivalence is unchanged by casting both families across equal requests.
Source: `04-calculus.tex:223–229`. -/
theorem testsJetEquivalent_of_request_cast
    {R R' S S' : PacketRequest m n k b} {ι ι' : Type}
    (h : R = S) (h' : R' = S')
    (A : ControlledPacketTests F b R ι)
    (A' : ControlledPacketTests F b R' ι')
    (order : ℕ) (i : ι) (i' : ι') (z : ℂ)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z) :
    TestsJetEquivalent order ((h ▸ A).test i) ((h' ▸ A').test i') z := by
  cases h
  cases h'
  exact hjet

/-- The raw atom reads the evaluation's raw lift.
Source: `04-calculus.tex:141–158`. -/
theorem packetAtom_raw_evaluation_lift
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) :
    ((PacketAtom.raw sign α).evaluation E).lift = (E.raw sign α).lift :=
  rfl

/-- The raw atom reads the evaluation's raw domain.
Source: `04-calculus.tex:141–158`. -/
theorem packetAtom_raw_domain
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) :
    (PacketAtom.raw sign α).domain E = E.domain sign α :=
  rfl

/-- Once the selected coherence thresholds of the controlled families are
ready, coherent atoms agree near the first test input. The two tags may differ.
Source: `04-calculus.tex:34–39,223–241`. -/
theorem packetCoherence_value_eventuallyEq
    {C : PacketCore Tag F n b} {order : ℕ}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (K : PacketCoherence C order plan)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan R).working ι)
    (A' : ControlledPacketTests F b (plan R').working ι')
    (E : ∀ i, PacketEvaluation C (A.test i))
    (E' : ∀ i, PacketEvaluation C (A'.test i))
    (hcover : A.Covers (plan R).comparisons)
    (hcover' : A'.Covers (plan R').comparisons)
    (horder : order ≤ (plan R).working.jetOrder)
    (horder' : order ≤ (plan R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (a : PacketAtom C)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C.primitiveLift ((a.evaluation (E i)).lift) =
      C.primitiveLift ((a.evaluation (E' i')).lift))
    (hz : z ∈ a.domain (E i)) (hz' : z ∈ a.domain (E' i'))
    (hready :
      (K.identifies R R' ι ι' A A' E E' hcover hcover').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K.identifies R R' ι ι' A A' E E' hcover hcover').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
    (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift)
      ((A'.test i').input z)) :
    a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)]
      a.function.value r'.representative := by
  exact (K.identifies R R' ι ι' A A' E E' hcover hcover').choose_spec.choose_spec.2.2
    i i' z a horder horder' hordinary hordinary' hjet hprim hz hz'
    hready hready' r r'

/-- A background germ of the sum is the first summand's coherent germ.
Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_background_value_eventuallyEq
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (j l : Fin m)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.background (C := C1) sign j l).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.background (C := C1) sign j l).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.background (C := C1) sign j l).domain (E1 i))
    (hz' : z ∈ (PacketAtom.background (C := C1) sign j l).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).background sign j l)
      (((PacketAtom.background (C := C1) sign j l).evaluation (E1 i)).lift)
      ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).background sign j l)
      (((PacketAtom.background (C := C1) sign j l).evaluation (E1' i')).lift)
      ((A'.test i').input z)) :
    ((sumPacketCore C1 C2 hfree hlift).background sign j l).value r.representative =ᶠ[𝓝
        ((A.test i).input z)]
      ((sumPacketCore C1 C2 hfree hlift).background sign j l).value r'.representative :=
  packetCoherence_value_eventuallyEq K1 R R' A A' E1 E1' hcover1 hcover1'
    horder horder' i i' z (PacketAtom.background (C := C1) sign j l) hordinary hordinary' hjet hprim hz hz'
    hready hready' r r'

/-- A logarithm germ of the sum is the first summand's coherent germ.
Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_logarithm_value_eventuallyEq
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (j l : Fin m)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.logarithm (C := C1) sign j l).domain (E1 i))
    (hz' : z ∈ (PacketAtom.logarithm (C := C1) sign j l).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).logarithm sign j l)
      (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1 i)).lift)
      ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).logarithm sign j l)
      (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1' i')).lift)
      ((A'.test i').input z)) :
    ((sumPacketCore C1 C2 hfree hlift).logarithm sign j l).value r.representative =ᶠ[𝓝
        ((A.test i).input z)]
      ((sumPacketCore C1 C2 hfree hlift).logarithm sign j l).value r'.representative :=
  packetCoherence_value_eventuallyEq K1 R R' A A' E1 E1' hcover1 hcover1'
    horder horder' i i' z (PacketAtom.logarithm (C := C1) sign j l) hordinary hordinary' hjet hprim hz hz'
    hready hready' r r'

/-- A cutoff germ of the sum is the first summand's coherent germ.
Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_cutoff_value_eventuallyEq
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (c : C1.Cutoff)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.cutoff (C := C1) c).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.cutoff (C := C1) c).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.cutoff (C := C1) c).domain (E1 i))
    (hz' : z ∈ (PacketAtom.cutoff (C := C1) c).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).cutoff c)
      (((PacketAtom.cutoff (C := C1) c).evaluation (E1 i)).lift) ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).cutoff c)
      (((PacketAtom.cutoff (C := C1) c).evaluation (E1' i')).lift)
      ((A'.test i').input z)) :
    ((sumPacketCore C1 C2 hfree hlift).cutoff c).value r.representative =ᶠ[𝓝
        ((A.test i).input z)]
      ((sumPacketCore C1 C2 hfree hlift).cutoff c).value r'.representative :=
  packetCoherence_value_eventuallyEq K1 R R' A A' E1 E1' hcover1 hcover1'
    horder horder' i i' z (PacketAtom.cutoff (C := C1) c) hordinary hordinary' hjet hprim hz hz'
    hready hready' r r'

/-- A background-raw germ of the sum is the first summand's coherent germ.
Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_backgroundRaw_value_eventuallyEq
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (node : Fin m) (sign : Bool) (label : PacketLabel m)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.backgroundRaw (C := C1) node sign label).domain (E1 i))
    (hz' : z ∈ (PacketAtom.backgroundRaw (C := C1) node sign label).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt (((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label)
      (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1 i)).lift)
      ((A.test i).input z))
    (r' : RepresentativeAt (((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label)
      (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1' i')).lift)
      ((A'.test i').input z)) :
    (((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label).value
        r.representative =ᶠ[𝓝 ((A.test i).input z)]
      (((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label).value
        r'.representative :=
  packetCoherence_value_eventuallyEq K1 R R' A A' E1 E1' hcover1 hcover1'
    horder horder' i i' z (PacketAtom.backgroundRaw (C := C1) node sign label) hordinary hordinary' hjet hprim
    hz hz' hready hready' r r'

/-- A raw germ of the sum agrees near a jet-equivalent input once each input is
coherent at its own primitive lift. The sum keeps only the first primitive lift,
so both agreements stay hypotheses. This is not coherence of the sum.
Source: `04-calculus.tex:184–196,223–241`. -/
theorem sumPacketCore_raw_germ_of_inputs
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    {plan2 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C2 R}
    (K1 : PacketCoherence C1 order plan1)
    (K2 : PacketCoherence C2 order plan2)
    (R R' : PacketRequest m n k b)
    (hwork : (plan2 R).working = (plan1 R).working)
    (hwork' : (plan2 R').working = (plan1 R').working)
    {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (E2 : ∀ i, PacketEvaluation C2 ((hwork.symm ▸ A).test i))
    (E2' : ∀ i, PacketEvaluation C2 ((hwork'.symm ▸ A').test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (hcover2 : (hwork.symm ▸ A).Covers (plan2 R).comparisons)
    (hcover2' : (hwork'.symm ▸ A').Covers (plan2 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (sign : Bool) (α : PacketLabel m)
    (hprim1 : C1.primitiveLift (((PacketAtom.raw (C := C1) sign α).evaluation (E1 i)).lift) =
      C1.primitiveLift (((PacketAtom.raw (C := C1) sign α).evaluation (E1' i')).lift))
    (hprim2 : C2.primitiveLift (((PacketAtom.raw (C := C2) sign α).evaluation (E2 i)).lift) =
      C2.primitiveLift (((PacketAtom.raw (C := C2) sign α).evaluation (E2' i')).lift))
    (hraw : ((E2 i).raw sign α).lift = ((E1 i).raw sign α).lift)
    (hraw' : ((E2' i').raw sign α).lift = ((E1' i').raw sign α).lift)
    (hz1 : z ∈ (PacketAtom.raw (C := C1) sign α).domain (E1 i))
    (hz1' : z ∈ (PacketAtom.raw (C := C1) sign α).domain (E1' i'))
    (hz2 : z ∈ (PacketAtom.raw (C := C2) sign α).domain (E2 i))
    (hz2' : z ∈ (PacketAtom.raw (C := C2) sign α).domain (E2' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re ∧
      (K2.identifies R R' ι ι' (hwork.symm ▸ A) (hwork'.symm ▸ A')
        E2 E2' hcover2 hcover2').choose.Ready
          ((hwork.symm ▸ A).test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re ∧
      (K2.identifies R R' ι ι' (hwork.symm ▸ A) (hwork'.symm ▸ A')
        E2 E2' hcover2 hcover2').choose_spec.choose.Ready
          ((hwork'.symm ▸ A').test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α)
      ((E1 i).raw sign α).lift ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α)
      ((E1' i').raw sign α).lift ((A'.test i').input z)) :
    ((sumPacketCore C1 C2 hfree hlift).raw sign α).value r.representative =ᶠ[𝓝
        ((A.test i).input z)]
      ((sumPacketCore C1 C2 hfree hlift).raw sign α).value r'.representative := by
  have horder2 : order ≤ (plan2 R).working.jetOrder := hwork.symm ▸ horder
  have horder2' : order ≤ (plan2 R').working.jetOrder := hwork'.symm ▸ horder'
  let A2 : ControlledPacketTests F b (plan2 R).working ι := hwork.symm ▸ A
  let A2' : ControlledPacketTests F b (plan2 R').working ι' := hwork'.symm ▸ A'
  have hordinary2 :=
    controlledPacketTests_real_domain_cast hwork.symm A i z hordinary
  have hordinary2' :=
    controlledPacketTests_real_domain_cast hwork'.symm A' i' z hordinary'
  have hjet2 :=
    testsJetEquivalent_of_request_cast hwork.symm hwork'.symm A A' order i i' z hjet
  have h1 : (C1.raw sign α).value r.representative.left =ᶠ[𝓝 ((A.test i).input z)]
      (C1.raw sign α).value r'.representative.left :=
    packetCoherence_value_eventuallyEq K1 R R' A A' E1 E1' hcover1 hcover1'
      horder horder' i i' z (PacketAtom.raw (C := C1) sign α) hordinary hordinary' hjet hprim1 hz1 hz1'
      hready.1 hready'.1
      ⟨r.representative.left, r.contains.1, r.same_lift⟩
      ⟨r'.representative.left, r'.contains.1, r'.same_lift⟩
  have htag2 : (C2.raw sign α).tag r.representative.right = ((E2 i).raw sign α).lift :=
    r.representative.tag_eq.symm.trans (r.same_lift.trans hraw.symm)
  have htag2' : (C2.raw sign α).tag r'.representative.right = ((E2' i').raw sign α).lift :=
    r'.representative.tag_eq.symm.trans (r'.same_lift.trans hraw'.symm)
  have hmem2 : (((hwork.symm ▸ A).test i).input z) ∈
      (C2.raw sign α).domain r.representative.right := by
    rw [controlledPacketTests_input_cast hwork.symm A i z]
    exact r.contains.2
  have hmem2' : (((hwork'.symm ▸ A').test i').input z) ∈
      (C2.raw sign α).domain r'.representative.right := by
    rw [controlledPacketTests_input_cast hwork'.symm A' i' z]
    exact r'.contains.2
  let s2 : RepresentativeAt (C2.raw sign α) ((E2 i).raw sign α).lift
      (((hwork.symm ▸ A).test i).input z) :=
    ⟨r.representative.right, hmem2, htag2⟩
  let s2' : RepresentativeAt (C2.raw sign α) ((E2' i').raw sign α).lift
      (((hwork'.symm ▸ A').test i').input z) :=
    ⟨r'.representative.right, hmem2', htag2'⟩
  have h2 : (C2.raw sign α).value s2.representative =ᶠ[𝓝
        (((hwork.symm ▸ A).test i).input z)]
      (C2.raw sign α).value s2'.representative :=
    packetCoherence_value_eventuallyEq (C := C2) (order := order) (plan := plan2)
      (ι := ι) (ι' := ι') K2 R R' A2 A2' E2 E2' hcover2 hcover2' horder2 horder2'
      i i' z (PacketAtom.raw (C := C2) sign α) hordinary2 hordinary2' hjet2 hprim2 hz2 hz2' hready.2 hready'.2
      s2 s2'
  have hmem' : ((A.test i).input z) ∈
      ((sumPacketCore C1 C2 hfree hlift).raw sign α).domain r'.representative := by
    rw [testsJetEquivalent_input hjet]
    exact r'.contains
  have h2at : (C2.raw sign α).value s2.representative =ᶠ[𝓝 ((A.test i).input z)]
      (C2.raw sign α).value s2'.representative :=
    congr_arg
      (fun p => (C2.raw sign α).value s2.representative =ᶠ[𝓝 p]
        (C2.raw sign α).value s2'.representative)
      (controlledPacketTests_input_cast hwork.symm A i z) ▸ h2
  have h2x : (C2.raw sign α).value r.representative.right =ᶠ[𝓝 ((A.test i).input z)]
      (C2.raw sign α).value r'.representative.right := by
    exact h2at
  exact sumPacketCore_raw_value_eventuallyEq C1 C2 hfree hlift sign α r
    ⟨r'.representative, hmem', r'.same_lift⟩ h1 h2x

/-- Independent jets agree at a point once the two representative values
agree near that point. The tags may differ. This is not tag overlap.
Source: `04-calculus.tex:98–100,223–241`. -/
theorem lifted_jet_of_eventuallyEq {d : ℕ} {g : LiftedFunction Tag d}
    {lift lift' : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (r' : RepresentativeAt g lift' x)
    (h : g.value r.representative =ᶠ[𝓝 x] g.value r'.representative)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g.value r.representative) x =
      complexIndependentJet word (g.value r'.representative) x :=
  (complexIndependentJet_eventuallyEq h word).self_of_nhds

/-- A representative at the second jet-equivalent input is a representative
at the first input. Source: `04-calculus.tex:223–229`. -/
def representativeAt_of_jetEquivalent
    {R R' : PacketRequest m n k b} {ι ι' : Type}
    {A : ControlledPacketTests F b R ι}
    {A' : ControlledPacketTests F b R' ι'}
    {order : ℕ} {i : ι} {i' : ι'} {z : ℂ}
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    {g : LiftedFunction Tag (n + k)} {lift : Tag}
    (r' : RepresentativeAt g lift ((A'.test i').input z)) :
    RepresentativeAt g lift ((A.test i).input z) :=
  ⟨r'.representative, (testsJetEquivalent_input hjet).symm ▸ r'.contains, r'.same_lift⟩

/-- Independent jets agree at the first jet-equivalent input once the values
agree near it. The second representative may sit at the other input.
Source: `04-calculus.tex:98–100,223–241`. -/
theorem lifted_jet_of_jetEquivalent
    {R R' : PacketRequest m n k b} {ι ι' : Type}
    {A : ControlledPacketTests F b R ι}
    {A' : ControlledPacketTests F b R' ι'}
    {order : ℕ} {i : ι} {i' : ι'} {z : ℂ}
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    {g : LiftedFunction Tag (n + k)} {lift lift' : Tag}
    (r : RepresentativeAt g lift ((A.test i).input z))
    (r' : RepresentativeAt g lift' ((A'.test i').input z))
    (h : g.value r.representative =ᶠ[𝓝 ((A.test i).input z)]
      g.value r'.representative)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (g.value r.representative) ((A.test i).input z) =
      complexIndependentJet word (g.value r'.representative) ((A.test i).input z) :=
  lifted_jet_of_eventuallyEq r (representativeAt_of_jetEquivalent hjet r') h word

/-- A raw jet of the sum agrees at a point once the raw values agree near it.
The two tags may differ. Source: `04-calculus.tex:184–196,223–241`. -/
theorem sumPacketCore_raw_jet_of_eventuallyEq
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    (sign : Bool) (α : PacketLabel m) {lift lift' : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α) lift x)
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α) lift' x)
    (h : ((sumPacketCore C1 C2 hfree hlift).raw sign α).value r.representative =ᶠ[𝓝 x]
      ((sumPacketCore C1 C2 hfree hlift).raw sign α).value r'.representative)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).raw sign α).value r.representative) x =
      complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).raw sign α).value r'.representative) x :=
  lifted_jet_of_eventuallyEq r r' h word

/-- A raw jet of the sum agrees at a jet-equivalent input once each input is
coherent at its own primitive lift. The sum keeps only the first primitive lift,
so both agreements stay hypotheses. This is not coherence of the sum.
Source: `04-calculus.tex:184–196,223–241`. -/
theorem sumPacketCore_raw_germ_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    {plan2 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C2 R}
    (K1 : PacketCoherence C1 order plan1)
    (K2 : PacketCoherence C2 order plan2)
    (R R' : PacketRequest m n k b)
    (hwork : (plan2 R).working = (plan1 R).working)
    (hwork' : (plan2 R').working = (plan1 R').working)
    {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (E2 : ∀ i, PacketEvaluation C2 ((hwork.symm ▸ A).test i))
    (E2' : ∀ i, PacketEvaluation C2 ((hwork'.symm ▸ A').test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (hcover2 : (hwork.symm ▸ A).Covers (plan2 R).comparisons)
    (hcover2' : (hwork'.symm ▸ A').Covers (plan2 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (sign : Bool) (α : PacketLabel m)
    (hprim1 : C1.primitiveLift (((PacketAtom.raw (C := C1) sign α).evaluation (E1 i)).lift) =
      C1.primitiveLift (((PacketAtom.raw (C := C1) sign α).evaluation (E1' i')).lift))
    (hprim2 : C2.primitiveLift (((PacketAtom.raw (C := C2) sign α).evaluation (E2 i)).lift) =
      C2.primitiveLift (((PacketAtom.raw (C := C2) sign α).evaluation (E2' i')).lift))
    (hraw : ((E2 i).raw sign α).lift = ((E1 i).raw sign α).lift)
    (hraw' : ((E2' i').raw sign α).lift = ((E1' i').raw sign α).lift)
    (hz1 : z ∈ (PacketAtom.raw (C := C1) sign α).domain (E1 i))
    (hz1' : z ∈ (PacketAtom.raw (C := C1) sign α).domain (E1' i'))
    (hz2 : z ∈ (PacketAtom.raw (C := C2) sign α).domain (E2 i))
    (hz2' : z ∈ (PacketAtom.raw (C := C2) sign α).domain (E2' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re ∧
      (K2.identifies R R' ι ι' (hwork.symm ▸ A) (hwork'.symm ▸ A')
        E2 E2' hcover2 hcover2').choose.Ready
          ((hwork.symm ▸ A).test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re ∧
      (K2.identifies R R' ι ι' (hwork.symm ▸ A) (hwork'.symm ▸ A')
        E2 E2' hcover2 hcover2').choose_spec.choose.Ready
          ((hwork'.symm ▸ A').test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α)
      ((E1 i).raw sign α).lift ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).raw sign α)
      ((E1' i').raw sign α).lift ((A'.test i').input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).raw sign α).value r.representative)
        ((A.test i).input z) =
      complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).raw sign α).value r'.representative)
        ((A.test i).input z) := by
  have hval :=
    sumPacketCore_raw_germ_of_inputs C1 C2 hfree hlift K1 K2 R R' hwork hwork' A A'
      E1 E1' E2 E2' hcover1 hcover1' hcover2 hcover2' horder horder' i i' z hordinary hordinary' hjet
      sign α hprim1 hprim2 hraw hraw' hz1 hz1' hz2 hz2' hready hready' r r'
  have hmem' : ((A.test i).input z) ∈
      ((sumPacketCore C1 C2 hfree hlift).raw sign α).domain r'.representative := by
    rw [testsJetEquivalent_input hjet]
    exact r'.contains
  exact sumPacketCore_raw_jet_of_eventuallyEq C1 C2 hfree hlift sign α r
    ⟨r'.representative, hmem', r'.same_lift⟩ hval word

/-- A background jet of the sum agrees at a jet-equivalent input. The atom
is the first summand's background. Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_background_germ_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (j l : Fin m)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.background (C := C1) sign j l).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.background (C := C1) sign j l).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.background (C := C1) sign j l).domain (E1 i))
    (hz' : z ∈ (PacketAtom.background (C := C1) sign j l).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).background sign j l)
      (((PacketAtom.background (C := C1) sign j l).evaluation (E1 i)).lift)
      ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).background sign j l)
      (((PacketAtom.background (C := C1) sign j l).evaluation (E1' i')).lift)
      ((A'.test i').input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).background sign j l).value r.representative)
        ((A.test i).input z) =
      complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).background sign j l).value r'.representative)
        ((A.test i).input z) :=
  lifted_jet_of_jetEquivalent hjet r r'
    (sumPacketCore_background_value_eventuallyEq C1 C2 hfree hlift K1 R R' A A' E1 E1'
      hcover1 hcover1' horder horder' i i' z sign j l hordinary hordinary' hjet hprim hz hz' hready hready'
      r r') word

/-- A logarithm jet of the sum agrees at a jet-equivalent input. The atom
is the first summand's logarithm. Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_logarithm_germ_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (j l : Fin m)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.logarithm (C := C1) sign j l).domain (E1 i))
    (hz' : z ∈ (PacketAtom.logarithm (C := C1) sign j l).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).logarithm sign j l)
      (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1 i)).lift)
      ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).logarithm sign j l)
      (((PacketAtom.logarithm (C := C1) sign j l).evaluation (E1' i')).lift)
      ((A'.test i').input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j l).value r.representative)
        ((A.test i).input z) =
      complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).logarithm sign j l).value r'.representative)
        ((A.test i).input z) :=
  lifted_jet_of_jetEquivalent hjet r r'
    (sumPacketCore_logarithm_value_eventuallyEq C1 C2 hfree hlift K1 R R' A A' E1 E1'
      hcover1 hcover1' horder horder' i i' z sign j l hordinary hordinary' hjet hprim hz hz' hready hready'
      r r') word

/-- A cutoff jet of the sum agrees at a jet-equivalent input. The atom is
the first summand's cutoff. Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_cutoff_germ_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (c : C1.Cutoff)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.cutoff (C := C1) c).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.cutoff (C := C1) c).evaluation (E1' i')).lift))
    (hz : z ∈ (PacketAtom.cutoff (C := C1) c).domain (E1 i))
    (hz' : z ∈ (PacketAtom.cutoff (C := C1) c).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).cutoff c)
      (((PacketAtom.cutoff (C := C1) c).evaluation (E1 i)).lift) ((A.test i).input z))
    (r' : RepresentativeAt ((sumPacketCore C1 C2 hfree hlift).cutoff c)
      (((PacketAtom.cutoff (C := C1) c).evaluation (E1' i')).lift)
      ((A'.test i').input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).cutoff c).value r.representative)
        ((A.test i).input z) =
      complexIndependentJet word
        (((sumPacketCore C1 C2 hfree hlift).cutoff c).value r'.representative)
        ((A.test i).input z) :=
  lifted_jet_of_jetEquivalent hjet r r'
    (sumPacketCore_cutoff_value_eventuallyEq C1 C2 hfree hlift K1 R R' A A' E1 E1'
      hcover1 hcover1' horder horder' i i' z c hordinary hordinary' hjet hprim hz hz' hready hready' r r')
    word

/-- A background-raw jet of the sum agrees at a jet-equivalent input. The
atom is the first summand's background raw.
Source: `04-calculus.tex:141–158,223–241`. -/
theorem sumPacketCore_backgroundRaw_germ_jet
    (C1 C2 : PacketCore Tag F n b)
    (hfree : C2.freeDomain = C1.freeDomain)
    (hlift : ∀ x, x ∈ C1.realDomain ∩ C2.realDomain → C2.realLift x = C1.realLift x)
    {order : ℕ}
    {plan1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R}
    (K1 : PacketCoherence C1 order plan1)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (plan1 R).working ι)
    (A' : ControlledPacketTests F b (plan1 R').working ι')
    (E1 : ∀ i, PacketEvaluation C1 (A.test i))
    (E1' : ∀ i, PacketEvaluation C1 (A'.test i))
    (hcover1 : A.Covers (plan1 R).comparisons)
    (hcover1' : A'.Covers (plan1 R').comparisons)
    (horder : order ≤ (plan1 R).working.jetOrder)
    (horder' : order ≤ (plan1 R').working.jetOrder)
    (i : ι) (i' : ι') (z : ℂ) (node : Fin m) (sign : Bool) (label : PacketLabel m)
    (hordinary : (z.re : ℂ) ∈ (A.test i).ordinary.domain)
    (hordinary' : (z.re : ℂ) ∈ (A'.test i').ordinary.domain)
    (hjet : TestsJetEquivalent order (A.test i) (A'.test i') z)
    (hprim : C1.primitiveLift
        (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1 i)).lift) =
      C1.primitiveLift
        (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation
          (E1' i')).lift))
    (hz : z ∈ (PacketAtom.backgroundRaw (C := C1) node sign label).domain (E1 i))
    (hz' : z ∈ (PacketAtom.backgroundRaw (C := C1) node sign label).domain (E1' i'))
    (hready :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose.Ready
        (A.test i).path z.re)
    (hready' :
      (K1.identifies R R' ι ι' A A' E1 E1' hcover1 hcover1').choose_spec.choose.Ready
        (A'.test i').path z.re)
    (r : RepresentativeAt
        (((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label)
      (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1 i)).lift)
      ((A.test i).input z))
    (r' : RepresentativeAt
        (((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label)
      (((PacketAtom.backgroundRaw (C := C1) node sign label).evaluation (E1' i')).lift)
      ((A'.test i').input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        ((((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label).value
          r.representative) ((A.test i).input z) =
      complexIndependentJet word
        ((((sumPacketCore C1 C2 hfree hlift).backgroundAtlas node).raw sign label).value
          r'.representative) ((A.test i).input z) :=
  lifted_jet_of_jetEquivalent hjet r r'
    (sumPacketCore_backgroundRaw_value_eventuallyEq C1 C2 hfree hlift K1 R R' A A'
      E1 E1' hcover1 hcover1' horder horder' i i' z node sign label hordinary hordinary' hjet hprim hz hz'
      hready hready' r r') word

#print axioms testsJetEquivalent_input
#print axioms controlledPacketTests_threshold_cast
#print axioms controlledPacketTests_input_cast
#print axioms controlledPacketTests_path_cast
#print axioms testsJetEquivalent_of_request_cast
#print axioms packetAtom_raw_evaluation_lift
#print axioms packetAtom_raw_domain
#print axioms packetCoherence_value_eventuallyEq
#print axioms sumPacketCore_background_value_eventuallyEq
#print axioms sumPacketCore_logarithm_value_eventuallyEq
#print axioms sumPacketCore_cutoff_value_eventuallyEq
#print axioms sumPacketCore_backgroundRaw_value_eventuallyEq
#print axioms sumPacketCore_raw_germ_of_inputs
#print axioms lifted_jet_of_eventuallyEq
#print axioms representativeAt_of_jetEquivalent
#print axioms lifted_jet_of_jetEquivalent
#print axioms sumPacketCore_raw_jet_of_eventuallyEq
#print axioms sumPacketCore_raw_germ_jet
#print axioms sumPacketCore_background_germ_jet
#print axioms sumPacketCore_logarithm_germ_jet
#print axioms sumPacketCore_cutoff_germ_jet
#print axioms sumPacketCore_backgroundRaw_germ_jet
#print axioms sumLifted_represented
#print axioms sumLiftedEvaluation
#print axioms sumLiftedEvaluation_lift
#print axioms sumLiftedEvaluation_jet
#print axioms sumPacketCore_evaluation
#print axioms sumPacketCore_evaluation_lift
#print axioms sumPacketCore_evaluation_domain
#print axioms sumPacketCore_evaluation_raw_jet
#print axioms sumPacketCore_anchorTests
#print axioms sumLifted_value_eventuallyEq
#print axioms sumPacketCore_raw_value_eventuallyEq
#print axioms sumPacketCore_background_atom_function
#print axioms sumPacketCore_logarithm_atom_function
#print axioms sumPacketCore_cutoff_atom_function
#print axioms sumPacketCore_backgroundRaw_atom_function
#print axioms sumPacketCore_evaluation_background_atom
#print axioms sumPacketCore_evaluation_logarithm_atom
#print axioms sumPacketCore_evaluation_cutoff_atom
#print axioms sumPacketCore_evaluation_backgroundRaw_atom

end Hilbert16.PacketDesign
