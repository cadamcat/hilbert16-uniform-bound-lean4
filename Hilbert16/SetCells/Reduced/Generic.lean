import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.PreparedPairComparability
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.CellClosure
import Hilbert16.SetCells.OMinimal.Definability
import Hilbert16.SetCells.OMinimal.GoodPoints
import Hilbert16.SetCells.OMinimal.Statements
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Corollaries
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Main
import Hilbert16.SetCells.Reduced.Writing
/-!
# Generic analyticity of definable functions

Reduced functions are definable, and analytic outside a closed definable set
with empty interior: on the interior of a cylinder of its cover, away from
the graph of the center and from the bad sets of the data, a prepared
writing is a composite of analytic functions. A definable function on an
open set has a graph defined by signs of reduced functions, hence it agrees
near most points with one of finitely many reduced functions.
-/

noncomputable section

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- A closed definable set with empty interior. -/
def Small {n : ℕ} (Z : Set (Space n)) : Prop :=
  IsClosed Z ∧ GloballySubanalytic Z ∧ interior Z = ∅

/-- A sign condition on a globally subanalytic function defines a globally subanalytic set. -/
theorem globallySubanalytic_sign_eq {n : ℕ} {g : Space n → ℝ}
    (hg : GloballySubanalyticOn univ g) (s : SignType) :
    GloballySubanalytic {x : Space n | SignType.sign (g x) = s} := by
  have hg_neg : GloballySubanalyticOn univ (fun x => -g x) :=
    hg.neg_on GloballySubanalytic.univ
  rcases s with _ | _ | _
  · have h1 : GloballySubanalytic {x : Space n | x ∈ univ ∧ g x ≤ 0} := hg.sublevel_nonpos
    have h2 : GloballySubanalytic {x : Space n | x ∈ univ ∧ -g x ≤ 0} := hg_neg.sublevel_nonpos
    convert h1.inter h2 using 1
    ext x
    simp only [mem_ofPred_eq, SignType.zero_eq_zero, sign_eq_zero_iff, mem_inter_iff,
      mem_univ, true_and, neg_nonpos]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
  · have h1 : GloballySubanalytic {x : Space n | x ∈ univ ∧ 0 < -g x} := hg_neg.positive
    convert h1 using 1
    ext x
    simp only [mem_ofPred_eq, SignType.neg_eq_neg_one, sign_eq_neg_one_iff, mem_univ,
      true_and, Left.neg_pos_iff]
  · have h1 : GloballySubanalytic {x : Space n | x ∈ univ ∧ 0 < g x} := hg.positive
    convert h1 using 1
    ext x
    simp only [mem_ofPred_eq, SignType.pos_eq_one, sign_eq_one_iff, mem_univ, true_and]

/-- Sets defined by signs of globally subanalytic functions are globally subanalytic. -/
theorem rset_globallySubanalytic_of {n : ℕ} {P : (Space n → ℝ) → Prop}
    (hP : ∀ {g : Space n → ℝ}, P g → GloballySubanalyticOn univ g)
    {S : Set (Space n)} (hS : RSet P S) :
    GloballySubanalytic S := by
  classical
  obtain ⟨k, g, hg, Q, rfl⟩ := hS
  let I := {τ : Fin k → SignType // Q τ}
  have hτ (τ : I) : GloballySubanalytic {x : Space n | ∀ i, SignType.sign (g i x) = τ.1 i} := by
    have h := GloballySubanalytic.iInter (fun i : Fin k =>
      globallySubanalytic_sign_eq (hP (hg i)) (τ.1 i))
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
  have hu := GloballySubanalytic.iUnion hτ
  convert hu using 1
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  exact ⟨fun hx => ⟨⟨fun i => SignType.sign (g i x), hx⟩, fun _ => rfl⟩,
    fun ⟨τ, hx⟩ => by rw [show (fun i => SignType.sign (g i x)) = τ.1 from funext hx]; exact τ.2⟩

/-- Cylinders over sign-defined bases with globally subanalytic boundary functions
are globally subanalytic. -/
theorem rcyl_globallySubanalytic_of {n : ℕ} {P : (Space n → ℝ) → Prop}
    (hP : ∀ {g : Space n → ℝ}, P g → GloballySubanalyticOn univ g)
    {C : Set (Space (n + 1))} (hC : RCyl P C) :
    GloballySubanalytic C := by
  obtain ⟨B, hB, hshape⟩ := hC
  have hBdef : GloballySubanalytic B := rset_globallySubanalytic_of hP hB
  have hBcyl : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ B} := by
    convert hBdef.polynomialPreimage (fun j : Fin n => MvPolynomial.X j.castSucc) using 1
    ext z
    simp only [mem_ofPred_eq, MvPolynomial.eval_X, Fin.init_def]
  rcases hshape with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, _, rfl⟩
  · exact hBcyl
  · exact (hP hφ).mono hBdef (subset_univ B)
  · have hd : GloballySubanalyticOn univ
        (fun z : Space (n + 1) => z (Fin.last n) - φ (Fin.init z)) :=
      (GloballySubanalyticOn.coordinate GloballySubanalytic.univ (Fin.last n)).sub
        ((hP hφ).comp_init GloballySubanalytic.univ) GloballySubanalytic.univ
    convert hBcyl.inter hd.positive using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, sub_pos]
  · have hd : GloballySubanalyticOn univ
        (fun z : Space (n + 1) => ψ (Fin.init z) - z (Fin.last n)) :=
      ((hP hψ).comp_init GloballySubanalytic.univ).sub
        (GloballySubanalyticOn.coordinate GloballySubanalytic.univ (Fin.last n))
        GloballySubanalytic.univ
    convert hBcyl.inter hd.positive using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, sub_pos]
  · have hd1 : GloballySubanalyticOn univ
        (fun z : Space (n + 1) => z (Fin.last n) - φ (Fin.init z)) :=
      (GloballySubanalyticOn.coordinate GloballySubanalytic.univ (Fin.last n)).sub
        ((hP hφ).comp_init GloballySubanalytic.univ) GloballySubanalytic.univ
    have hd2 : GloballySubanalyticOn univ
        (fun z : Space (n + 1) => ψ (Fin.init z) - z (Fin.last n)) :=
      ((hP hψ).comp_init GloballySubanalytic.univ).sub
        (GloballySubanalyticOn.coordinate GloballySubanalytic.univ (Fin.last n))
        GloballySubanalytic.univ
    convert (hBcyl.inter hd1.positive).inter hd2.positive using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, sub_pos, and_assoc]

/-- Convert a `SetCells.Reduced.Writing P C f` into a `DefinableReducedWriting C f`
once the base class `P` is known to consist of globally subanalytic functions. -/
def definableReducedWriting_of_writing {n : ℕ} {P : (Space n → ℝ) → Prop}
    (hP : ∀ {g : Space n → ℝ}, P g → GloballySubanalyticOn univ g)
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : Writing P C f) :
    DefinableReducedWriting C f where
  θ := W.θ
  A := W.A
  r := W.r
  M := W.M
  c := W.c
  q := W.q
  V := W.V
  O := W.O
  hθ := hP W.hθ
  hA := hP W.hA
  hc := fun j => hP (W.hc j)
  hO := W.hO
  hV := W.hV
  hVpos := W.hVpos
  hbdd := W.hbdd
  hclosure := W.hclosure
  hcenter := W.hcenter
  heq := W.heq

/-- Reduced functions are definable: by induction on the dimension, with
`IsCompact.globallySubanalyticOn_subset_of_analyticOnNhd`
(`Hilbert16/Preparation/CompactAnalyticDefinability.lean:20`) for the units of the
writings. Source: refs/lion-rolin-1997-aif-1583.txt:178–200 (les fonctions réduites
sont sous-analytiques globales). -/
theorem R_definable : ∀ (n : ℕ) {f : Space n → ℝ}, R n f → GloballySubanalyticOn univ f
  | 0 => fun _ => GloballySubanalyticOn.of_Space_zero _
  | n + 1 => fun ⟨_k, C, hC, hcov, hW⟩ => by
      have ih : ∀ {g : Space n → ℝ}, R n g → GloballySubanalyticOn univ g :=
        fun hg => R_definable n hg
      refine GloballySubanalyticOn.of_finite_cover hcov (fun i => ?_)
      have hCi : GloballySubanalytic (C i) := rcyl_globallySubanalytic_of ih (hC i)
      exact (definableReducedWriting_of_writing ih (hW i).some).globallySubanalyticOn hCi

/-- Sets defined by signs of reduced functions are definable. -/
theorem rset_globallySubanalytic {n : ℕ} {S : Set (Space n)} (hS : RSet (R n) S) :
    GloballySubanalytic S :=
  rset_globallySubanalytic_of (fun hg => R_definable n hg) hS

/-! ### Algebra of `Small` sets and topological boundaries -/

theorem Small.empty {n : ℕ} : Small (∅ : Set (Space n)) :=
  ⟨isClosed_empty, GloballySubanalytic.empty, interior_empty⟩

theorem Small.union {n : ℕ} {Z₁ Z₂ : Set (Space n)} (h₁ : Small Z₁) (h₂ : Small Z₂) :
    Small (Z₁ ∪ Z₂) := by
  refine ⟨h₁.1.union h₂.1, h₁.2.1.union h₂.2.1, ?_⟩
  rw [interior_union_isClosed_of_interior_empty h₁.1 h₂.2.2, h₁.2.2]

theorem Small.iUnion_fin {n : ℕ} : ∀ {k : ℕ} {Z : Fin k → Set (Space n)},
    (∀ i, Small (Z i)) → Small (⋃ i, Z i)
  | 0, Z, _ => by
      convert Small.empty using 1
      ext x
      simp
  | k + 1, Z, hZ => by
      have h1 : Small (⋃ i : Fin k, Z i.castSucc) :=
        Small.iUnion_fin (fun i => hZ i.castSucc)
      have h2 : Small (Z (Fin.last k)) := hZ (Fin.last k)
      convert h1.union h2 using 1
      ext x
      simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨i, hi⟩ => ?_,
        fun h => h.elim (fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩) (fun hl => ⟨Fin.last k, hl⟩)⟩
      revert hi
      exact Fin.lastCases (fun hi => Or.inr hi) (fun j hj => Or.inl ⟨j, hj⟩) i

/-- The interior of a globally subanalytic set is globally subanalytic. -/
theorem _root_.Hilbert16.Preparation.GloballySubanalytic.interior {n : ℕ} {S : Set (Space n)}
    (hS : GloballySubanalytic S) :
    GloballySubanalytic (_root_.interior S) := by
  have hdef : OMinimal.Def (fun x : Space n =>
      ∃ η : ℝ, 0 < η ∧ ∀ x' : Space n, OMinimal.InBox x x' η → x' ∈ S) := by
    refine OMinimal.Def.exists' (OMinimal.Def.and
      (OMinimal.Def.lt (OMinimal.IsPoly.const 0) (OMinimal.IsPoly.coord _)) ?_)
    refine OMinimal.Def.forallBlock (OMinimal.Def.imp
      (OMinimal.Def.inBox
        (fun k => OMinimal.IsPoly.coord (Fin.castAdd n (Fin.castSucc k)))
        (fun k => OMinimal.IsPoly.coord (Fin.natAdd (n + 1) k))
        (OMinimal.IsPoly.coord (Fin.castAdd n (Fin.last n))))
      (OMinimal.Def.mem hS (fun k => OMinimal.IsPoly.coord (Fin.natAdd (n + 1) k))))
  convert hdef.set using 1
  ext x
  simp only [mem_ofPred_eq, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨η, hη, hsub⟩
    refine ⟨η, hη, fun x' hx' => hsub ((OMinimal.inBox_iff hη).mp hx')⟩
  · rintro ⟨η, hη, hsub⟩
    refine ⟨η, hη, fun x' hx' => hsub x' ((OMinimal.inBox_iff hη).mpr hx')⟩

theorem interior_diff_self_interior {X : Type*} [TopologicalSpace X] (E : Set X) :
    interior (E \ interior E) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxE : x ∈ E \ interior E := interior_subset hx
  have hsub : interior (E \ interior E) ⊆ interior E :=
    interior_maximal (interior_subset.trans sdiff_subset) isOpen_interior
  exact hxE.2 (hsub hx)

/-- If a globally subanalytic function `g` is continuous off a small set `Z`,
then `SignType.sign ∘ g` is locally constant off the small set `Z ∪ (E \ interior E)`
where `E = {x | g x = 0}`. -/
theorem exists_small_sign_const {n : ℕ} {g : Space n → ℝ}
    (hg_def : GloballySubanalyticOn univ g)
    {Z : Set (Space n)} (hZ : Small Z) (hg_cont : ∀ x ∉ Z, ContinuousAt g x) :
    ∃ W : Set (Space n), Small W ∧
      ∀ x ∉ W, ∀ᶠ y in nhds x, SignType.sign (g y) = SignType.sign (g x) := by
  let E : Set (Space n) := {x | SignType.sign (g x) = 0}
  have hE_eq : ∀ x, x ∈ E ↔ g x = 0 := by
    intro x
    simp [E, sign_eq_zero_iff]
  have hE_def : GloballySubanalytic E := globallySubanalytic_sign_eq hg_def 0
  let W : Set (Space n) := Z ∪ (E \ interior E)
  have hW_closed : IsClosed W := by
    rw [← closure_subset_iff_isClosed, closure_union, hZ.1.closure_eq]
    rintro x (hxZ | hxE)
    · exact Or.inl hxZ
    · by_cases hxZ : x ∈ Z
      · exact Or.inl hxZ
      · right
        have hx_not_int : x ∉ interior E := by
          have hcl : closure (E \ interior E) ⊆ (interior E)ᶜ :=
            closure_minimal (fun y hy => hy.2) isOpen_interior.isClosed_compl
          exact hcl hxE
        refine ⟨(hE_eq x).mpr ?_, hx_not_int⟩
        by_contra hne
        have hev : ∀ᶠ y in nhds x, g y ≠ 0 := (hg_cont x hxZ).eventually_ne hne
        obtain ⟨y, hy_ne, hy_mem⟩ :=
          mem_closure_iff_nhds.mp (closure_mono sdiff_subset hxE) _ hev
        exact hy_ne ((hE_eq y).mp hy_mem)
  have hW_def : GloballySubanalytic W :=
    hZ.2.1.union (hE_def.inter hE_def.interior.compl)
  have hW_int : interior W = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hZ.1 (interior_diff_self_interior E), hZ.2.2]
  refine ⟨W, ⟨hW_closed, hW_def, hW_int⟩, fun x hxW => ?_⟩
  have hxZ : x ∉ Z := fun h => hxW (Or.inl h)
  have hxE : x ∉ E \ interior E := fun h => hxW (Or.inr h)
  rcases lt_trichotomy (g x) 0 with hneg | hzero | hpos
  · have hsign : SignType.sign (g x) = -1 := sign_eq_neg_one_iff.mpr hneg
    filter_upwards [(hg_cont x hxZ).eventually (gt_mem_nhds hneg)] with y hy
    rw [hsign, sign_eq_neg_one_iff.mpr hy]
  · have hx_in_E : x ∈ E := (hE_eq x).mpr hzero
    have hx_int : x ∈ interior E := by
      by_contra hnot
      exact hxE ⟨hx_in_E, hnot⟩
    have hsign : SignType.sign (g x) = 0 := sign_eq_zero_iff.mpr hzero
    filter_upwards [mem_interior_iff_mem_nhds.mp hx_int] with y hy
    rw [hsign, sign_eq_zero_iff.mpr ((hE_eq y).mp hy)]
  · have hsign : SignType.sign (g x) = 1 := sign_eq_one_iff.mpr hpos
    filter_upwards [(hg_cont x hxZ).eventually (lt_mem_nhds hpos)] with y hy
    rw [hsign, sign_eq_one_iff.mpr hy]

/-- For any class `P` of definable functions that are analytic outside small sets,
the non-interior points of any `RSet P` lie in a small set. -/
theorem rset_boundary_small_of {n : ℕ} {P : (Space n → ℝ) → Prop}
    (hP_def : ∀ {g : Space n → ℝ}, P g → GloballySubanalyticOn univ g)
    (hP_an : ∀ {g : Space n → ℝ}, P g → ∃ Z : Set (Space n), Small Z ∧ ∀ x ∉ Z, AnalyticAt ℝ g x)
    {S : Set (Space n)} (hS : RSet P S) :
    ∃ Z : Set (Space n), Small Z ∧ S \ interior S ⊆ Z := by
  classical
  obtain ⟨k, g, hg, Q, rfl⟩ := hS
  have hW (i : Fin k) : ∃ W : Set (Space n), Small W ∧
      ∀ x ∉ W, ∀ᶠ y in nhds x, SignType.sign (g i y) = SignType.sign (g i x) := by
    obtain ⟨Z, hZ, han⟩ := hP_an (hg i)
    exact exists_small_sign_const (hP_def (hg i)) hZ (fun x hx => (han x hx).continuousAt)
  choose W hW_small hW_const using hW
  refine ⟨⋃ i : Fin k, W i, Small.iUnion_fin hW_small, fun x ⟨hxS, hx_not_int⟩ => ?_⟩
  by_contra hxW
  rw [mem_iUnion, not_exists] at hxW
  have hev : ∀ᶠ y in nhds x, ∀ i : Fin k, SignType.sign (g i y) = SignType.sign (g i x) :=
    Filter.eventually_all.mpr (fun i => hW_const i x (hxW i))
  apply hx_not_int
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hev] with y hy
  rw [show (fun i => SignType.sign (g i y)) = (fun i => SignType.sign (g i x)) from funext hy]
  exact hxS

/-- Cylinder lift `{z : Space (n + 1) | Fin.init z ∈ Z}` of a base subset `Z`. -/
def cylLiftSet {n : ℕ} (Z : Set (Space n)) : Set (Space (n + 1)) :=
  {z | (Fin.init z : Space n) ∈ Z}

theorem Small.cylLift {n : ℕ} {Z : Set (Space n)} (hZ : Small Z) :
    Small (cylLiftSet Z) := by
  refine ⟨hZ.1.preimage OMinimal.continuous_init, OMinimal.Def.mem_init hZ.2.1, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  have hopen : IsOpen ((fun w : Space (n + 1) => (Fin.init w : Space n)) '' interior (cylLiftSet Z)) :=
    OMinimal.isOpenMap_init _ isOpen_interior
  have hsub : (fun w : Space (n + 1) => (Fin.init w : Space n)) '' interior (cylLiftSet Z) ⊆
      interior Z := by
    refine interior_maximal ?_ hopen
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ cylLiftSet Z := interior_subset hw
    exact hw'
  have hmem : (Fin.init z : Space n) ∈ interior Z := hsub (mem_image_of_mem _ hz)
  rw [hZ.2.2] at hmem
  exact hmem

/-- Graph of `θ` union the cylinder over its bad set `Z`. -/
def guardedGraphSet {n : ℕ} (Z : Set (Space n)) (θ : Space n → ℝ) : Set (Space (n + 1)) :=
  cylLiftSet Z ∪ {z | z (Fin.last n) = θ (Fin.init z)}

theorem interior_graph_eq_empty {n : ℕ} (θ : Space n → ℝ) :
    interior {z : Space (n + 1) | z (Fin.last n) = θ (Fin.init z)} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
  obtain ⟨ε, hε, hball⟩ := hz
  have hz_eq : z (Fin.last n) = θ (Fin.init z) := hball (Metric.mem_ball_self hε)
  let w : Space (n + 1) := Fin.snoc (Fin.init z) (z (Fin.last n) + ε / 2)
  have hw_ball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [w, Fin.snoc_last, Real.dist_eq]
      rw [show z (Fin.last n) + ε / 2 - z (Fin.last n) = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    · simp only [w, Fin.snoc_castSucc, Fin.init, dist_self]
      exact hε
  have hw_eq : w (Fin.last n) = θ (Fin.init w) := hball hw_ball
  simp only [w, Fin.snoc_last, Fin.init_snoc] at hw_eq
  linarith

theorem Small.guardedGraph {n : ℕ} {Z : Set (Space n)} (hZ : Small Z)
    {θ : Space n → ℝ} (hθ_def : GloballySubanalyticOn univ θ)
    (hθ_cont : ∀ x ∉ Z, ContinuousAt θ x) :
    Small (guardedGraphSet Z θ) := by
  have hcyl : Small (cylLiftSet Z) := hZ.cylLift
  refine ⟨?_, hcyl.2.1.union (OMinimal.Def.last_eq_fun hθ_def), ?_⟩
  · rw [← closure_subset_iff_isClosed, guardedGraphSet, closure_union, hcyl.1.closure_eq]
    rintro z (hzZ | hzG)
    · exact Or.inl hzZ
    · by_cases hzZ : z ∈ cylLiftSet Z
      · exact Or.inl hzZ
      · right
        change z (Fin.last n) = θ (Fin.init z)
        by_contra hne
        have hcont : ContinuousAt (fun w : Space (n + 1) => w (Fin.last n) - θ (Fin.init w)) z :=
          OMinimal.continuous_last.continuousAt.sub
            ((hθ_cont (Fin.init z) hzZ).comp OMinimal.continuous_init.continuousAt)
        have hev := hcont.eventually_ne (sub_ne_zero.mpr hne)
        obtain ⟨w, hw_ne, hw_eq⟩ := mem_closure_iff_nhds.mp hzG _ hev
        exact hw_ne (sub_eq_zero.mpr hw_eq)
  · rw [guardedGraphSet, interior_union_isClosed_of_interior_empty hcyl.1 (interior_graph_eq_empty θ),
      hcyl.2.2]

/-- For any class `P` of definable functions that are analytic outside small sets,
the non-interior points of any `RCyl P` lie in a small set. -/
theorem rcyl_boundary_small_of {n : ℕ} {P : (Space n → ℝ) → Prop}
    (hP_def : ∀ {g : Space n → ℝ}, P g → GloballySubanalyticOn univ g)
    (hP_an : ∀ {g : Space n → ℝ}, P g → ∃ Z : Set (Space n), Small Z ∧ ∀ x ∉ Z, AnalyticAt ℝ g x)
    {C : Set (Space (n + 1))} (hC : RCyl P C) :
    ∃ Z : Set (Space (n + 1)), Small Z ∧ C \ interior C ⊆ Z := by
  obtain ⟨B, hB, hshape⟩ := hC
  obtain ⟨ZB, hZB, hBsub⟩ := rset_boundary_small_of hP_def hP_an hB
  have hB_nhds : ∀ z : Space (n + 1), (Fin.init z : Space n) ∈ B → z ∉ cylLiftSet ZB →
      ∀ᶠ w in nhds z, (Fin.init w : Space n) ∈ B := by
    intro z hzB hzZ
    have hz_int : z ∈ (fun w : Space (n + 1) => (Fin.init w : Space n)) ⁻¹' interior B := by
      change (Fin.init z : Space n) ∈ interior B
      by_contra hnot
      exact hzZ (hBsub ⟨hzB, hnot⟩)
    have hopen : IsOpen ((fun w : Space (n + 1) => (Fin.init w : Space n)) ⁻¹' interior B) :=
      isOpen_interior.preimage OMinimal.continuous_init
    filter_upwards [hopen.mem_nhds hz_int] with w hw
    exact interior_subset hw
  rcases hshape with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, _, rfl⟩
  · refine ⟨cylLiftSet ZB, hZB.cylLift, fun z ⟨hzB, hz_not_int⟩ => ?_⟩
    by_contra hzZ
    exact hz_not_int (mem_interior_iff_mem_nhds.mpr (hB_nhds z hzB hzZ))
  · obtain ⟨Zφ, hZφ, hφ_an⟩ := hP_an hφ
    refine ⟨guardedGraphSet Zφ φ,
      hZφ.guardedGraph (hP_def hφ) (fun x hx => (hφ_an x hx).continuousAt),
      fun z ⟨⟨_, hz_eq⟩, _⟩ => Or.inr hz_eq⟩
  · obtain ⟨Zφ, hZφ, hφ_an⟩ := hP_an hφ
    refine ⟨cylLiftSet ZB ∪ guardedGraphSet Zφ φ,
      hZB.cylLift.union (hZφ.guardedGraph (hP_def hφ) (fun x hx => (hφ_an x hx).continuousAt)),
      fun z ⟨⟨hzB, hz_lt⟩, hz_not_int⟩ => ?_⟩
    by_contra hzZ
    rcases not_or.mp hzZ with ⟨hzZB, hzG⟩
    have hzZφ : Fin.init z ∉ Zφ := fun h => hzG (Or.inl h)
    have hcont : ContinuousAt (fun w : Space (n + 1) => w (Fin.last n) - φ (Fin.init w)) z :=
      OMinimal.continuous_last.continuousAt.sub
        (((hφ_an _ hzZφ).continuousAt).comp OMinimal.continuous_init.continuousAt)
    have hev_lt : ∀ᶠ w in nhds z, φ (Fin.init w) < w (Fin.last n) := by
      filter_upwards [hcont.eventually (lt_mem_nhds (sub_pos.mpr hz_lt))] with w hw
      exact sub_pos.mp hw
    apply hz_not_int
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hB_nhds z hzB hzZB, hev_lt] with w hwB hw_lt
    exact ⟨hwB, hw_lt⟩
  · obtain ⟨Zψ, hZψ, hψ_an⟩ := hP_an hψ
    refine ⟨cylLiftSet ZB ∪ guardedGraphSet Zψ ψ,
      hZB.cylLift.union (hZψ.guardedGraph (hP_def hψ) (fun x hx => (hψ_an x hx).continuousAt)),
      fun z ⟨⟨hzB, hz_lt⟩, hz_not_int⟩ => ?_⟩
    by_contra hzZ
    rcases not_or.mp hzZ with ⟨hzZB, hzG⟩
    have hzZψ : Fin.init z ∉ Zψ := fun h => hzG (Or.inl h)
    have hcont : ContinuousAt (fun w : Space (n + 1) => ψ (Fin.init w) - w (Fin.last n)) z :=
      (((hψ_an _ hzZψ).continuousAt).comp OMinimal.continuous_init.continuousAt).sub
        OMinimal.continuous_last.continuousAt
    have hev_lt : ∀ᶠ w in nhds z, w (Fin.last n) < ψ (Fin.init w) := by
      filter_upwards [hcont.eventually (lt_mem_nhds (sub_pos.mpr hz_lt))] with w hw
      exact sub_pos.mp hw
    apply hz_not_int
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hB_nhds z hzB hzZB, hev_lt] with w hwB hw_lt
    exact ⟨hwB, hw_lt⟩
  · obtain ⟨Zφ, hZφ, hφ_an⟩ := hP_an hφ
    obtain ⟨Zψ, hZψ, hψ_an⟩ := hP_an hψ
    refine ⟨(cylLiftSet ZB ∪ guardedGraphSet Zφ φ) ∪ guardedGraphSet Zψ ψ,
      (hZB.cylLift.union (hZφ.guardedGraph (hP_def hφ) (fun x hx => (hφ_an x hx).continuousAt))).union
        (hZψ.guardedGraph (hP_def hψ) (fun x hx => (hψ_an x hx).continuousAt)),
      fun z ⟨⟨hzB, hz_lt1, hz_lt2⟩, hz_not_int⟩ => ?_⟩
    by_contra hzZ
    rcases not_or.mp hzZ with ⟨hz1, hzGψ⟩
    rcases not_or.mp hz1 with ⟨hzZB, hzGφ⟩
    have hzZφ : Fin.init z ∉ Zφ := fun h => hzGφ (Or.inl h)
    have hzZψ : Fin.init z ∉ Zψ := fun h => hzGψ (Or.inl h)
    have hcont1 : ContinuousAt (fun w : Space (n + 1) => w (Fin.last n) - φ (Fin.init w)) z :=
      OMinimal.continuous_last.continuousAt.sub
        (((hφ_an _ hzZφ).continuousAt).comp OMinimal.continuous_init.continuousAt)
    have hcont2 : ContinuousAt (fun w : Space (n + 1) => ψ (Fin.init w) - w (Fin.last n)) z :=
      (((hψ_an _ hzZψ).continuousAt).comp OMinimal.continuous_init.continuousAt).sub
        OMinimal.continuous_last.continuousAt
    have hev_lt1 : ∀ᶠ w in nhds z, φ (Fin.init w) < w (Fin.last n) := by
      filter_upwards [hcont1.eventually (lt_mem_nhds (sub_pos.mpr hz_lt1))] with w hw
      exact sub_pos.mp hw
    have hev_lt2 : ∀ᶠ w in nhds z, w (Fin.last n) < ψ (Fin.init w) := by
      filter_upwards [hcont2.eventually (lt_mem_nhds (sub_pos.mpr hz_lt2))] with w hw
      exact sub_pos.mp hw
    apply hz_not_int
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hB_nhds z hzB hzZB, hev_lt1, hev_lt2] with w hwB hw_lt1 hw_lt2
    exact ⟨hwB, hw_lt1, hw_lt2⟩

/-! ### Analyticity of reduced writings and generic analyticity -/

def initCLM (n : ℕ) : Space (n + 1) →L[ℝ] Space n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castSucc i))

def lastCLM (n : ℕ) : Space (n + 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.last n)

theorem analyticAt_abs_of_ne_zero {m : ℕ} {g : Space m → ℝ} {z : Space m}
    (hg : AnalyticAt ℝ g z) (hne : g z ≠ 0) :
    AnalyticAt ℝ (fun w => |g w|) z := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine hg.neg.congr ?_
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hneg)] with w hw
    exact (abs_of_neg hw).symm
  · refine hg.congr ?_
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
    exact (abs_of_pos hw).symm

/-- On the interior of its cylinder, away from the center graph and the bad sets
of its base data, a prepared writing is analytic. -/
theorem Writing.analyticAt_of_interior {n : ℕ} {P : (Space n → ℝ) → Prop}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : Writing P C f) {z : Space (n + 1)} (hz : z ∈ interior C)
    (hθ : AnalyticAt ℝ W.θ (Fin.init z))
    (hA : AnalyticAt ℝ W.A (Fin.init z))
    (hc : ∀ j, AnalyticAt ℝ (W.c j) (Fin.init z))
    (hne : z (Fin.last n) ≠ W.θ (Fin.init z)) :
    AnalyticAt ℝ f z := by
  have hinit_an : AnalyticAt ℝ (fun w : Space (n + 1) => Fin.init w) z :=
    (initCLM n).analyticAt z
  have hlast_an : AnalyticAt ℝ (fun w : Space (n + 1) => w (Fin.last n)) z :=
    (lastCLM n).analyticAt z
  have hdiff_an : AnalyticAt ℝ (fun w : Space (n + 1) => w (Fin.last n) - W.θ (Fin.init w)) z :=
    hlast_an.sub (hθ.comp hinit_an)
  have hdist_an : AnalyticAt ℝ (dist₁ W.θ) z :=
    analyticAt_abs_of_ne_zero hdiff_an (sub_ne_zero.mpr hne)
  have hdist_pos : 0 < dist₁ W.θ z := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmono_an : AnalyticAt ℝ (monoArgs W.θ W.c W.q) z :=
    AnalyticAt.pi (fun j => ((hc j).comp hinit_an).mul
      (analyticAt_rpow_const_of_pos hdist_an hdist_pos (W.q j : ℝ)))
  have hzC : z ∈ C := interior_subset hz
  have hmono_mem : monoArgs W.θ W.c W.q z ∈ W.O :=
    W.hclosure (subset_closure (mem_image_of_mem _ hzC))
  have hV_an : AnalyticAt ℝ (fun w => W.V (monoArgs W.θ W.c W.q w)) z :=
    (W.hV _ hmono_mem).comp hmono_an
  have hrhs_an : AnalyticAt ℝ
      (fun w => W.A (Fin.init w) * dist₁ W.θ w ^ (W.r : ℝ) * W.V (monoArgs W.θ W.c W.q w)) z :=
    ((hA.comp hinit_an).mul (analyticAt_rpow_const_of_pos hdist_an hdist_pos (W.r : ℝ))).mul hV_an
  refine hrhs_an.congr ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with w hw
  exact (W.heq w hw).symm

/-- Small bad set for a single prepared writing on the interior of its cylinder. -/
theorem Writing.exists_small_bad {n : ℕ} {P : (Space n → ℝ) → Prop}
    (hP_def : ∀ {g : Space n → ℝ}, P g → GloballySubanalyticOn univ g)
    (hP_an : ∀ {g : Space n → ℝ}, P g → ∃ Z : Set (Space n), Small Z ∧ ∀ x ∉ Z, AnalyticAt ℝ g x)
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ} (W : Writing P C f) :
    ∃ Z : Set (Space (n + 1)), Small Z ∧ ∀ z ∈ interior C, z ∉ Z → AnalyticAt ℝ f z := by
  obtain ⟨Zθ, hZθ, hθ_an⟩ := hP_an W.hθ
  obtain ⟨ZA, hZA, hA_an⟩ := hP_an W.hA
  choose Zc hZc hc_an using fun j => hP_an (W.hc j)
  let Z : Set (Space (n + 1)) :=
    (guardedGraphSet Zθ W.θ ∪ cylLiftSet ZA) ∪ ⋃ j : Fin W.M, cylLiftSet (Zc j)
  have hZ_small : Small Z :=
    ((hZθ.guardedGraph (hP_def W.hθ) (fun x hx => (hθ_an x hx).continuousAt)).union hZA.cylLift).union
      (Small.iUnion_fin (fun j => (hZc j).cylLift))
  refine ⟨Z, hZ_small, fun z hz_int hzZ => ?_⟩
  rcases not_or.mp hzZ with ⟨hz1, hzc⟩
  rcases not_or.mp hz1 with ⟨hzθG, hzA⟩
  rcases not_or.mp hzθG with ⟨hzθ, hne⟩
  rw [mem_iUnion, not_exists] at hzc
  exact W.analyticAt_of_interior hz_int (hθ_an _ hzθ) (hA_an _ hzA)
    (fun j => hc_an j _ (hzc j)) hne

/-- Reduced functions are analytic outside a small set: by induction on the
dimension, off the closures of the graphs of the centers and of the cylinder
boundaries, off the bad sets of the data and of the bases.
Source: 09-subdivision.tex:50–56;
refs/lion-rolin-1997-aif-1583.txt:178–200 (écritures réduites). -/
theorem R_analytic_off : ∀ (n : ℕ) {f : Space n → ℝ}, R n f →
    ∃ Z : Set (Space n), Small Z ∧ ∀ x ∉ Z, AnalyticAt ℝ f x
  | 0, f, _ => by
      refine ⟨∅, Small.empty, fun x _ => ?_⟩
      have hconst : f = fun _ => f 0 := funext (fun y => congrArg f (Subsingleton.elim y 0))
      rw [hconst]
      exact analyticAt_const
  | n + 1, _, ⟨k, C, hC, hcov, hW⟩ => by
      have ih_def : ∀ {g : Space n → ℝ}, R n g → GloballySubanalyticOn univ g :=
        fun hg => R_definable n hg
      have ih_an : ∀ {g : Space n → ℝ}, R n g →
          ∃ Z : Set (Space n), Small Z ∧ ∀ x ∉ Z, AnalyticAt ℝ g x :=
        fun hg => R_analytic_off n hg
      choose ZC hZC hCsub using fun i => rcyl_boundary_small_of ih_def ih_an (hC i)
      choose ZW hZW hWan using fun i => (hW i).some.exists_small_bad ih_def ih_an
      refine ⟨⋃ i : Fin k, (ZC i ∪ ZW i),
        Small.iUnion_fin (fun i => (hZC i).union (hZW i)), fun z hzZ => ?_⟩
      obtain ⟨i, hzi⟩ := hcov z
      rw [mem_iUnion, not_exists] at hzZ
      rcases not_or.mp (hzZ i) with ⟨hzZC, hzZW⟩
      have hz_int : z ∈ interior (C i) := by
        by_contra hnot
        exact hzZC (hCsub i ⟨hzi, hnot⟩)
      exact hWan i z hz_int hzZW

/-- The points of a set defined by signs of reduced functions that are not
interior lie in a small set: off the bad sets of the defining functions they are
continuous, so the signs are locally constant except on boundaries of zero sets. -/
theorem rset_boundary_small {n : ℕ} {S : Set (Space n)} (hS : RSet (R n) S) :
    ∃ Z : Set (Space n), Small Z ∧ S \ interior S ⊆ Z :=
  rset_boundary_small_of (fun hg => R_definable n hg) (fun hg => R_analytic_off n hg) hS

/-- A cylinder `D` in `Space (m + 1)` contained in the graph of `g` over `X`
has a sign-defined base `B` on which `g` agrees with a reduced function `φ`
(non-graph cylinders contained in a function graph have empty base). -/
theorem rcyl_sub_graph_extract {m : ℕ} {X : Set (Space m)} {g : Space m → ℝ}
    {D : Set (Space (m + 1))}
    (hD : RCyl (R m) D)
    (hsub : D ⊆ {w : Space (m + 1) | Fin.init w ∈ X ∧ w (Fin.last m) = g (Fin.init w)}) :
    ∃ (B : Set (Space m)) (φ : Space m → ℝ),
      RSet (R m) B ∧
      R m φ ∧
      (∀ z, Fin.snoc z (g z) ∈ D → z ∈ B) ∧
      (∀ z ∈ B, g z = φ z) := by
  have hRm := (reduced_all m).2
  obtain ⟨B, hB, hshape⟩ := hD
  rcases hshape with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, hlt, rfl⟩
  · refine ⟨B, fun _ => 0, hB, hRm.const 0, fun z hz => ?_, fun z hz => ?_⟩
    · simpa only [mem_ofPred_eq, Fin.init_snoc] using hz
    · have h0 : Fin.snoc z 0 ∈ {w : Space (m + 1) | Fin.init w ∈ B} := by
        simp only [mem_ofPred_eq, Fin.init_snoc]; exact hz
      have h1 : Fin.snoc z 1 ∈ {w : Space (m + 1) | Fin.init w ∈ B} := by
        simp only [mem_ofPred_eq, Fin.init_snoc]; exact hz
      have hg0 : (0 : ℝ) = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h0).2
      have hg1 : (1 : ℝ) = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h1).2
      linarith
  · refine ⟨B, φ, hB, hφ, fun z hz => ?_, fun z hz => ?_⟩
    · simpa only [mem_ofPred_eq, Fin.init_snoc] using hz.1
    · have hφz : Fin.snoc z (φ z) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧ w (Fin.last m) = φ (Fin.init w)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hz, trivial⟩
      have hgz : φ z = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub hφz).2
      exact hgz.symm
  · refine ⟨B, fun _ => 0, hB, hRm.const 0, fun z hz => ?_, fun z hz => ?_⟩
    · simpa only [mem_ofPred_eq, Fin.init_snoc] using hz.1
    · have h1 : Fin.snoc z (φ z + 1) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧ φ (Fin.init w) < w (Fin.last m)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hz, by linarith⟩
      have h2 : Fin.snoc z (φ z + 2) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧ φ (Fin.init w) < w (Fin.last m)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hz, by linarith⟩
      have hg1 : φ z + 1 = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h1).2
      have hg2 : φ z + 2 = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h2).2
      linarith
  · refine ⟨B, fun _ => 0, hB, hRm.const 0, fun z hz => ?_, fun z hz => ?_⟩
    · simpa only [mem_ofPred_eq, Fin.init_snoc] using hz.1
    · have h1 : Fin.snoc z (ψ z - 1) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧ w (Fin.last m) < ψ (Fin.init w)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hz, by linarith⟩
      have h2 : Fin.snoc z (ψ z - 2) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧ w (Fin.last m) < ψ (Fin.init w)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hz, by linarith⟩
      have hg1 : ψ z - 1 = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h1).2
      have hg2 : ψ z - 2 = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h2).2
      linarith
  · refine ⟨B, fun _ => 0, hB, hRm.const 0, fun z hz => ?_, fun z hz => ?_⟩
    · simpa only [mem_ofPred_eq, Fin.init_snoc] using hz.1
    · have hltz := hlt z hz
      have h1 : Fin.snoc z ((2 * φ z + ψ z) / 3) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧
            φ (Fin.init w) < w (Fin.last m) ∧ w (Fin.last m) < ψ (Fin.init w)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hz, by linarith, by linarith⟩
      have h2 : Fin.snoc z ((φ z + 2 * ψ z) / 3) ∈
          {w : Space (m + 1) | Fin.init w ∈ B ∧
            φ (Fin.init w) < w (Fin.last m) ∧ w (Fin.last m) < ψ (Fin.init w)} := by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hz, by linarith, by linarith⟩
      have hg1 : (2 * φ z + ψ z) / 3 = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h1).2
      have hg2 : (φ z + 2 * ψ z) / 3 = g z := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hsub h2).2
      linarith

/-- Definable functions on open sets are analytic off a definable set with empty
interior: the graph is a finite union of graphs of reduced functions over
sign-defined bases, and the function agrees with one of them on a neighborhood
of each point interior to its base and off its bad set.
Source: 09-subdivision.tex:50–56 (analytic refinement
inside preparation); refs/lion-rolin-1997-aif-1583.txt:178–200 (reduced writings). -/
theorem genericAnalyticity_of_reduced : OMinimal.GenericAnalyticity := by
  intro d U f _hUopen hUdef hf
  classical
  have hΓ : RSet (R (d + 1))
      {w : Space (d + 1) | Fin.init w ∈ U ∧ w (Fin.last d) = f (Fin.init w)} :=
    rset_of_globallySubanalytic hf
  obtain ⟨m, D, hD, hΓeq⟩ := exists_rcyl_union (reduced_all d).2 hΓ
  have hDsub (j : Fin m) :
      D j ⊆ {w : Space (d + 1) | Fin.init w ∈ U ∧ w (Fin.last d) = f (Fin.init w)} := by
    rw [hΓeq]
    exact subset_iUnion D j
  choose B φ hB hφ hBcov hφeq using fun j => rcyl_sub_graph_extract (hD j) (hDsub j)
  choose ZB hZB hBsub using fun j => rset_boundary_small (hB j)
  choose Zφ hZφ hφan using fun j => R_analytic_off d (hφ j)
  let Z₀ : Set (Space d) := ⋃ j : Fin m, (ZB j ∪ Zφ j)
  have hZ₀ : Small Z₀ := Small.iUnion_fin (fun j => (hZB j).union (hZφ j))
  refine ⟨U ∩ Z₀, inter_subset_left, hUdef.inter hZ₀.2.1, ?_, fun x hxU hxZ => ?_⟩
  · rw [interior_inter, hZ₀.2.2, inter_empty]
  · have hxZ₀ : x ∉ Z₀ := fun h => hxZ ⟨hxU, h⟩
    have hmem : Fin.snoc x (f x) ∈ ⋃ j : Fin m, D j := by
      rw [← hΓeq]
      simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hxU, trivial⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    have hxB : x ∈ B j := hBcov j x hj
    rw [mem_iUnion, not_exists] at hxZ₀
    rcases not_or.mp (hxZ₀ j) with ⟨hxZB, hxZφ⟩
    have hx_int : x ∈ interior (B j) := by
      by_contra hnot
      exact hxZB (hBsub j ⟨hxB, hnot⟩)
    refine (hφan j x hxZφ).congr ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hx_int] with y hy
    exact (hφeq j y hy).symm

end Hilbert16.SetCells.Reduced

