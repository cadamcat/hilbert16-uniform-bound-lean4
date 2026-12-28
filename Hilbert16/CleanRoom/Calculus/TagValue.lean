import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The value of a lifted function at one tag

The representatives of a lifted function with one tag agree on their overlaps, so they glue to one function on the
union of their domains, smooth there. Along a test, the values at one tag of the backgrounds of all nodes are the
background of a determination of the path of the test, on the points whose input is covered.
Source: `04-calculus.tex:90–109,223–241,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

section Tag

variable {Tag : Type} {d : ℕ}

/-- The points covered by the representatives with one tag. -/
def liftedTagDomain (L : LiftedFunction Tag d) (τ : Tag) : Set (ComplexSpace d) :=
  {x | ∃ r, L.tag r = τ ∧ x ∈ L.domain r}

theorem liftedTagDomain_open (L : LiftedFunction Tag d) (τ : Tag) : IsOpen (liftedTagDomain L τ) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨r, hr, hx⟩ =>
    ⟨L.domain r, fun _ hy => ⟨r, hr, hy⟩, L.domain_open r, hx⟩

/-- The value of any representative with one tag whose domain contains the point, and zero elsewhere. -/
def liftedTagValue (L : LiftedFunction Tag d) (τ : Tag) (x : ComplexSpace d) : ℂ := by
  classical
  exact if h : ∃ r, L.tag r = τ ∧ x ∈ L.domain r then L.value h.choose x else 0

theorem liftedTagValue_actual (L : LiftedFunction Tag d) {τ : Tag} {r : L.Representative}
    (hr : L.tag r = τ) {x : ComplexSpace d} (hx : x ∈ L.domain r) : liftedTagValue L τ x = L.value r x := by
  classical
  have h : ∃ r, L.tag r = τ ∧ x ∈ L.domain r := ⟨r, hr, hx⟩
  unfold liftedTagValue
  rw [dif_pos h]
  exact L.overlap _ r (h.choose_spec.1.trans hr.symm) ⟨h.choose_spec.2, hx⟩

theorem liftedTagValue_eventually (L : LiftedFunction Tag d) {τ : Tag} {r : L.Representative}
    (hr : L.tag r = τ) {x : ComplexSpace d} (hx : x ∈ L.domain r) : liftedTagValue L τ =ᶠ[𝓝 x] L.value r := by
  filter_upwards [(L.domain_open r).mem_nhds hx] with y hy
  exact liftedTagValue_actual L hr hy

theorem liftedTagValue_smooth (L : LiftedFunction Tag d) (τ : Tag) :
    ContDiffOn ℝ (⊤ : ℕ∞) (liftedTagValue L τ) (liftedTagDomain L τ) := by
  intro x ⟨r, hr, hx⟩
  have local_ : ContDiffAt ℝ (⊤ : ℕ∞) (L.value r) x :=
    (L.smooth r x hx).contDiffAt ((L.domain_open r).mem_nhds hx)
  exact (local_.congr_of_eventuallyEq (liftedTagValue_eventually L hr hx)).contDiffWithinAt

end Tag

section Along

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

theorem testInput_contDiffOn (T : PacketTest F n b R) :
    ContDiffOn ℝ (⊤ : ℕ∞) T.input (T.ordinary.domain ∩ T.path.domain) := fun _ hz =>
  ((Hilbert16.PacketCalculus.PacketTest.input_analyticAt T hz.1 hz.2).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

/-- The points of a test whose input is covered, for every node, by a representative with the given tag. -/
def tagRoom (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) (τ : Tag) : Set ℂ :=
  (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹' (⋂ l, liftedTagDomain (L l) τ)

theorem tagRoom_open (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) (τ : Tag) :
    IsOpen (tagRoom T L τ) :=
  (testInput_contDiffOn T).continuousOn.isOpen_inter_preimage (T.ordinary.domain_open.inter T.path.domain_open)
    (isOpen_iInter_of_finite fun l => liftedTagDomain_open (L l) τ)

theorem tagRoom_smooth (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) (τ : Tag) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z l => liftedTagValue (L l) τ (T.input z)) (tagRoom T L τ) :=
  contDiffOn_pi.mpr fun l => (liftedTagValue_smooth (L l) τ).comp ((testInput_contDiffOn T).mono inter_subset_left)
    fun _ hz => mem_iInter.mp hz.2 l

/-- The determination of the path of a test whose background is the value at one tag of the backgrounds of the
nodes along the input of the test. -/
def tagDetermination (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) (τ : Tag) :
    BandDetermination T.path :=
  BandDetermination.ofBackground T.path (fun z l => liftedTagValue (L l) τ (T.input z)) (tagRoom_open T L τ)
    (tagRoom_smooth T L τ) fun _ hz => hz.1.2

theorem tagDetermination_domain (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) (τ : Tag) :
    (tagDetermination T L τ).domain = tagRoom T L τ := rfl

theorem tagDetermination_background (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) (τ : Tag)
    (z : ℂ) (l : Fin m) : (tagDetermination T L τ).background z l = liftedTagValue (L l) τ (T.input z) := rfl

/-- Near a point whose input lies in a representative with the tag, the background of a node is that
representative along the input. -/
theorem tagDetermination_eventually (T : PacketTest F n b R) (L : Fin m → LiftedFunction Tag (n + k)) {τ : Tag}
    {l : Fin m} {r : (L l).Representative} (hr : (L l).tag r = τ) {z : ℂ} (hord : z ∈ T.ordinary.domain)
    (hpath : z ∈ T.path.domain) (hx : T.input z ∈ (L l).domain r) :
    (fun w => (tagDetermination T L τ).background w l) =ᶠ[𝓝 z] fun w => (L l).value r (T.input w) := by
  have continuous : ContinuousAt T.input z :=
    (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T hord hpath).continuousAt
  filter_upwards [continuous.preimage_mem_nhds (liftedTagValue_eventually (L l) hr hx)] with w hw
  exact hw

end Along

end Hilbert16.CleanRoom
