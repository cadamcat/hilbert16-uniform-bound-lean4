import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
/-! # The analytic leaf of the canonical list

An analytic leaf of a presentation, an analytic function `G` on an open set `U` around the ordinary point with a real
germ `g`, is a datum of an analytic function of the ordinary coordinates, with a quarter of the radius of a ball in `U`
(`OrdinaryAnalytic.ofLeaf`). A certified realization of the leaf has its central domains over `U` and its real room
over the real room of the frame, so the real room of the frame has its ordinary part in `U`
(`OrdinaryAnalytic.ofLeaf_inside`). The function on the frame is then appended to every list with the law of a list:
it realizes the leaf, with the central value `G` of the ordinary part, the germ of `g` at exponent zero only, and the
value of the leaf as real function, on the real room of the frame (`OrdinaryAnalytic.analyticLeaf`).
Source: `04-calculus.tex:95–109,185–209,1107–1144`; `11-counting.tex:838–894`. -/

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

end Hilbert16.CleanRoom.OrdinaryAnalytic
