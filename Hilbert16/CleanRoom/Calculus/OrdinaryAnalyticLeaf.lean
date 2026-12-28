import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The analytic leaf of the canonical list

An analytic leaf of a presentation, an analytic function `G` on an open set `U` around the ordinary point with a real
germ `g`, is a datum of an analytic function of the ordinary coordinates, with a quarter of the radius of a ball in `U`
(`OrdinaryAnalytic.ofLeaf`). A certified realization of the leaf has its central domains over `U` and its real room
over the real room of the frame, so the real room of the frame has its ordinary part in `U`
(`OrdinaryAnalytic.ofLeaf_inside`). The function on the frame is then appended to every list with the law of a list:
it realizes the leaf, with the central value `G` of the ordinary part, the germ of `g` at exponent zero only, and the
value of the leaf as real function, on the real room of the frame (`OrdinaryAnalytic.analyticLeaf`).
Source: `04-calculus.tex:95–109,185–209,1107–1144`; `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.CanonicalList
open scoped Topology

variable {Tag Tag₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The radius of a ball around the ordinary point inside an open set which contains it. -/
def leafBall {U : Set (ComplexSpace n)} (op : IsOpen U) (base : (fun i => (b i : ℂ)) ∈ U) : ℝ :=
  Classical.choose (Metric.isOpen_iff.mp op _ base)

theorem leafBall_spec {U : Set (ComplexSpace n)} (op : IsOpen U) (base : (fun i => (b i : ℂ)) ∈ U) :
    0 < leafBall op base ∧ ball (fun i => (b i : ℂ)) (leafBall op base) ⊆ U :=
  Classical.choose_spec (Metric.isOpen_iff.mp op _ base)

/-- The datum of an analytic leaf, with a quarter of the radius of a ball in its domain. -/
def ofLeaf (g : Space n → ℝ) (G : ComplexSpace n → ℂ) (U : Set (ComplexSpace n)) (real : AnalyticAt ℝ g b)
    (op : IsOpen U) (base : (fun i => (b i : ℂ)) ∈ U) (hol : AnalyticOnNhd ℂ G U)
    (germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)) : Datum n b where
  value := G
  domain := U
  domain_open := op
  analytic := hol
  real := g
  real_analytic := real
  germ := germ
  radius := leafBall op base / 4
  radius_pos := div_pos (leafBall_spec op base).1 four_pos
  ball := (closedBall_subset_ball (by linarith [(leafBall_spec op base).1])).trans (leafBall_spec op base).2

variable (Tag₀) (K : PacketCore Tag F n b)

/-- A certified realization of an analytic leaf puts the ordinary part of the real room of the frame in the domain of
the leaf: the real room of the realization holds that of the frame, and its central domains lie over the domain. -/
theorem ofLeaf_inside {g : Space n → ℝ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} {real : AnalyticAt ℝ g b}
    {op : IsOpen U} {base : (fun i => (b i : ℂ)) ∈ U} {hol : AnalyticOnNhd ℂ G U}
    {germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)}
    (cert : Certified Tag₀ K (.analytic g G U real op base hol germ : RootExpression C)) :
    ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ (ofLeaf g G U real op base hol germ).domain := by
  obtain ⟨w, Q, realizes, room, _⟩ := cert
  have built : RootExpression.ordinary g G real Q ∧
      ∀ r x, x ∈ Q.central.domain r → (fun i => x (Fin.castAdd k i)) ∈ U := realizes
  intro x hx
  exact built.2 (Q.realCentral x (room hx)).representative _ (Q.realCentral x (room hx)).contains

/-- The analytic rule on the ordinary coordinates: a list with the law of a list over the frame passes to the list with
the analytic function of the ordinary coordinates on the frame appended, which realizes a certified analytic leaf.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:95–109,185–209,1107–1144`; `11-counting.tex:838–894`. -/
theorem analyticLeaf : AnalyticLeaf (C := C) Tag₀ K := by
  intro g G U real op base hol germ cert t Y law
  let L := ofLeaf g G U real op base hol germ
  have inside := ofLeaf_inside Tag₀ K cert
  obtain ⟨w, Q, realizes, room, value⟩ := cert
  have built : RootExpression.ordinary g G real Q ∧
      ∀ r x, x ∈ Q.central.domain r → (fun i => x (Fin.castAdd k i)) ∈ U := realizes
  refine ⟨L.atom K inside, ?_, ⟨ULift.up (), ⟨⟨fun _ _ _ => rfl, ?_, ?_⟩, fun _ _ hx => hx.2⟩, ?_, subset_rfl⟩⟩
  · obtain ⟨V, near, order, flaw, one, regime, c₀, core⟩ := law
    refine ⟨V, near, order, Datum.finiteListLaw flaw c₀ core L inside, one, regime, Fin.castSucc c₀, ?_⟩
    rw [Fin.snoc_castSucc]
    exact core
  · intro sign
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff
      (0 : Retest.FlagExponent m) = _
    rw [Retest.CoefficientArray.coeff_constantHom, if_pos rfl]
    rfl
  · intro sign ν ne
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff ν = 0
    rw [Retest.CoefficientArray.coeff_constantHom, if_neg ne]
  · intro x hx
    have hQ := room hx
    rw [← value x hQ, ← Q.realFunction_identity x hQ]
    exact (built.1.1 (Q.realCentral x hQ).representative _ (Q.realCentral x hQ).contains).symm

#print axioms ofLeaf
#print axioms ofLeaf_inside
#print axioms analyticLeaf

end Hilbert16.CleanRoom.OrdinaryAnalytic
