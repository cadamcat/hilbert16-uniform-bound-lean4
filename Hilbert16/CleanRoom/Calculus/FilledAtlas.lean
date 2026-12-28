import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalModels.StableRealField
/-! # Atlases with their ordinary coefficients at the terminal depth

The terminal raw functions of a packet are ordinary coefficients. In a filled atlas they are read as the coefficients on whole
neighbourhoods of the ordinary point, at every determination, also where the raw function of the packet has no representative. The raw
functions of the bands are those of the packet.
Source: `04-calculus.tex:90–109,141–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A coefficient with the zero germ vanishes near the complex ordinary point. Source: `04-calculus.tex:90–109`. -/
theorem coefficient_vanishes {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) (zero : c = 0) :
    ∀ᶠ y in 𝓝 (complexify b), A.value y = 0 := by
  have real : ∀ᶠ t in 𝓝 b, A.value (complexify t) = 0 := by
    have h := A.coefficient_germ.trans (congrArg (fun c : ComplexOrdinaryGerm b => (c : Germ (𝓝 b) ℂ)) zero)
    exact Germ.coe_eq.mp h
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp A.domain_open _ A.contains_germ
  obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.mp real
  let ρ := min r s
  have ρ0 : 0 < ρ := lt_min r0 s0
  have same := realCenteredSheetOverlap (q := 1) (fun y _ => A.value y) (fun _ _ => 0) (fun _ => 0) b b ρ ρ
    (fun y hy => AnalyticAt.pi fun _ => A.analytic y (hr (ball_subset_ball (min_le_left _ _) hy))) (fun y _ => analyticAt_const)
    (fun t ht => funext fun _ => by
      have near : t ∈ ball b s := by
        have := ball_subset_ball (min_le_right r s) ht
        rwa [mem_ball, dist_eq_norm, TerminalModels.norm_complexify_sub, ← dist_eq_norm] at this
      rw [show A.value (complexify t) = 0 from hs near]
      simp [complexify])
    (fun t _ => funext fun _ => by simp [complexify])
  filter_upwards [ball_mem_nhds _ ρ0] with y hy
  exact congrFun (same ⟨hy, hy⟩) 0

open Classical in
/-- A coefficient on the part of its domain where it vanishes nearby if its germ is zero. -/
def roomCoefficient {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) : OrdinaryCoefficient n b c where
  domain := A.domain ∩ if c = 0 then interior {y | A.value y = 0} else univ
  domain_open := A.domain_open.inter (by split_ifs <;> [exact isOpen_interior; exact isOpen_univ])
  contains_germ := ⟨A.contains_germ, by
    split_ifs with h
    · exact mem_interior_iff_mem_nhds.mpr (coefficient_vanishes A h)
    · trivial⟩
  value := A.value
  analytic := A.analytic.mono inter_subset_left
  coefficient_germ := A.coefficient_germ

theorem roomCoefficient_zero {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) (zero : c = 0) {y : ComplexSpace n}
    (hy : y ∈ (roomCoefficient A).domain) : A.value y = 0 := by
  have h := hy.2
  rw [ite_eq_left zero] at h
  exact (interior_subset : interior {y | A.value y = 0} ⊆ _) h

/-- The room on which a terminal coefficient of an atlas is read. -/
def coefficientRoom (A : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) : Set (ComplexSpace n) := (roomCoefficient (A.coefficient sign ν)).domain

theorem coefficientRoom_open (A : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) : IsOpen (coefficientRoom A sign ν) :=
  (roomCoefficient (A.coefficient sign ν)).domain_open

theorem coefficientRoom_contains (A : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) : complexify b ∈ coefficientRoom A sign ν :=
  (roomCoefficient (A.coefficient sign ν)).contains_germ

theorem coefficientRoom_subset (A : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) : coefficientRoom A sign ν ⊆ (A.coefficient sign ν).domain :=
  inter_subset_left

/-- The raw functions of a filled atlas. -/
def filledRaw (A : PacketAtlas Tag F n b) (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if h : α.1.val = m ∧ 0 < m then ordinaryLifted Tag k (roomCoefficient (A.coefficient sign (castLeaf α h.1))) else A.raw sign α

theorem filledRaw_band (A : PacketAtlas Tag F n b) (sign : Bool) (j : Fin m) (α : Space j.castSucc.val) :
    filledRaw A sign ⟨j.castSucc, α⟩ = A.raw sign ⟨j.castSucc, α⟩ :=
  dite_eq_right fun h => absurd h.1 j.isLt.ne

theorem filledRaw_root (A : PacketAtlas Tag F n b) (sign : Bool) : filledRaw A sign (PacketLabel.root m) = A.raw sign (PacketLabel.root m) :=
  dite_eq_right fun h => h.2.ne h.1

theorem filledRaw_leaf (A : PacketAtlas Tag F n b) (sign : Bool) (positive : 0 < m) (ν : Space m) :
    filledRaw A sign (PacketLabel.leaf m ν) = ordinaryLifted Tag k (roomCoefficient (A.coefficient sign ν)) :=
  dite_eq_left ⟨rfl, positive⟩

/-- The atlas with its ordinary coefficients at the terminal depth. Source: `04-calculus.tex:90–109`. -/
def filled (A : PacketAtlas Tag F n b) : PacketAtlas Tag F n b :=
  { A with
    raw := filledRaw A
    raw_independent := fun sign α => by
      by_cases h : α.1.val = m ∧ 0 < m
      · rw [filledRaw, dite_eq_left h]
        exact ordinaryLifted_independent Tag k _ _ _
      · rw [filledRaw, dite_eq_right h]
        exact A.raw_independent sign α
    root_coverage := fun sign => by
      rw [filledRaw_root]
      exact A.root_coverage sign
    root_identity := fun sign => by
      rw [filledRaw_root]
      exact A.root_identity sign
    terminal_identity := fun sign ν => by
      by_cases h : 0 < m
      · rw [filledRaw_leaf A sign h]
        exact fun _ _ _ _ => rfl
      · have e : filledRaw A sign (PacketLabel.leaf m ν) = A.raw sign (PacketLabel.leaf m ν) := dite_eq_right fun h' => h h'.2
        rw [e]
        exact A.terminal_identity sign ν
    absent_raw := fun sign j α a out => by
      by_cases h : (PacketLabel.child j α a).1.val = m ∧ 0 < m
      · rw [filledRaw, dite_eq_left h]
        intro r x hx
        refine roomCoefficient_zero _ (A.tree.absent_leaf sign _ j ?_) hx
        rwa [castLeaf_child, castLeaf_child_prefix]
      · rw [filledRaw, dite_eq_right h]
        exact A.absent_raw sign j α a out }

/-- The terminal raw functions of a filled atlas are read at every determination over the rooms of the coefficients.
Source: `04-calculus.tex:90–109`. -/
theorem filled_leaf (A : PacketAtlas Tag F n b) (positive : 0 < m) (sign : Bool) (ν : Space m) {x : ComplexSpace (n + k)}
    (hx : (fun j => x (Fin.castAdd k j)) ∈ coefficientRoom A sign ν) (t : Tag) :
    ∃ r : RepresentativeAt ((filled A).raw sign (PacketLabel.leaf m ν)) t x,
      ((filled A).raw sign (PacketLabel.leaf m ν)).value r.representative = fun y => (A.coefficient sign ν).value fun j => y (Fin.castAdd k j) := by
  have key : ∀ g : LiftedFunction Tag (n + k), g = ordinaryLifted Tag k (roomCoefficient (A.coefficient sign ν)) →
      ∃ r : RepresentativeAt g t x, g.value r.representative = fun y => (A.coefficient sign ν).value fun j => y (Fin.castAdd k j) := by
    rintro _ rfl
    exact ⟨⟨t, hx, rfl⟩, rfl⟩
  exact key _ (filledRaw_leaf A sign positive ν)

/-- The terminal raw functions of a filled atlas do not depend on the determination. -/
theorem filled_marksFree (A : PacketAtlas Tag F n b) (positive : 0 < m) : TerminalMarksFree (filled A) := by
  intro sign ν r t
  have key : ∀ g : LiftedFunction Tag (n + k), g = ordinaryLifted Tag k (roomCoefficient (A.coefficient sign ν)) →
      ∀ r : g.Representative, ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r := by
    rintro _ rfl r
    exact ⟨t, rfl, rfl, rfl⟩
  exact key _ (filledRaw_leaf A sign positive ν) r

/-- Over the rooms of the coefficients a terminal raw function of the atlas has the values of the filled one, near every point.
Source: `04-calculus.tex:90–109`. -/
theorem filled_leaf_germ (A : PacketAtlas Tag F n b) (positive : 0 < m) (sign : Bool) (ν : Space m) {t t' : Tag} {x : ComplexSpace (n + k)}
    (hx : (fun j => x (Fin.castAdd k j)) ∈ coefficientRoom A sign ν) (r : RepresentativeAt (A.raw sign (PacketLabel.leaf m ν)) t x) :
    ∃ r' : RepresentativeAt ((filled A).raw sign (PacketLabel.leaf m ν)) t' x,
      ((filled A).raw sign (PacketLabel.leaf m ν)).value r'.representative =ᶠ[𝓝 x] (A.raw sign (PacketLabel.leaf m ν)).value r.representative := by
  obtain ⟨r', value⟩ := filled_leaf A positive sign ν hx t'
  refine ⟨r', ?_⟩
  rw [value]
  have cont : Continuous fun y : ComplexSpace (n + k) => fun j : Fin n => y (Fin.castAdd k j) :=
    continuous_pi fun _ => continuous_apply _
  filter_upwards [((A.raw sign (PacketLabel.leaf m ν)).domain_open r.representative).mem_nhds r.contains,
    ((coefficientRoom_open A sign ν).preimage cont).mem_nhds hx] with y h1 h2
  exact (A.terminal_identity sign ν _ y h1 (coefficientRoom_subset A sign ν h2)).symm

#print axioms filled
#print axioms filled_leaf
#print axioms filled_marksFree
#print axioms filled_leaf_germ

end Hilbert16.CleanRoom.Series
