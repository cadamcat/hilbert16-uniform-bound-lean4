import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeExogenous
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Comparisons along arbitrary admitted regimes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

namespace Retention

/-- The comparisons hold locally along every actual regime of the
refined chart. -/
def MatchesAlong (g : Retention E D) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop,
    g.project (W.point a) ∈ E.field.core.realDomain ∧
    ∀ᶠ x in 𝓝 (W.point a), x ∈ D.field.core.realDomain ∧
      g.project x ∈ E.field.core.realDomain ∧ D.input x = E.input (g.project x) ∧ g.matchesAt x

/-- Admission of the projected points along arbitrary regimes. -/
def ProjectedRegimes (g : Retention E D) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop,
    g.project (W.point a) ∈ E.field.core.realDomain

/-- The only additional starting-chart obligation is admission of the
projected arbitrary-regime points. The slot, scale and input comparisons
then hold locally along every such regime. -/
theorem Primitive.matchesAlong {g : Retention E D} {s : ℕ → ℕ} (initial : g.Primitive s)
    (admission : g.ProjectedRegimes) : g.MatchesAlong := by
  obtain ⟨r,hr,scales⟩ := initial.common_scales
  have input := initial.input_eq
  have count := (E.empty_frame initial.1).1
  have count' := (D.empty_frame initial.2.1).1
  intro W
  filter_upwards [admission W,W.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a ha ho
  refine ⟨ha,?_⟩
  have projected : Continuous (g.project (𝕜 := ℝ)) := by rw [g.project_eq]; exact ContinuousLinearMap.continuous _
  have ord : Continuous D.field.ordinaryInput := (coordinateSelector (Fin.castAdd D.k)).continuous
  filter_upwards [D.field.core.realDomain_open.mem_nhds (W.admissible a),
    projected.tendsto (W.point a) |>.eventually (E.field.core.realDomain_open.mem_nhds ha),
    ord.tendsto (W.point a) |>.eventually (isOpen_ball.mem_nhds ho)] with x hx hy close
  refine ⟨hx,hy,congrFun input x,scales x hx hy (mem_ball.mp close),?_⟩
  intro i
  have old : i = 0 := Fin.ext (by have hi := i.isLt; omega)
  have new : g.slot i = 0 := Fin.ext (by have hi := (g.slot i).isLt; omega)
  rw [new,old]
  exact initial.common_value hx hy

/-- Relative admission is automatic when the old room is reflected by
admission to the original chart under its independent input selection. -/
theorem Primitive.projectedRegimes_of_input_domain {g : Retention E D} {s : ℕ → ℕ}
    (initial : g.Primitive s)
    (reflects : ∀ x, E.input x ∈ P.core.realDomain → x ∈ E.field.core.realDomain) :
    g.ProjectedRegimes := by
  intro W
  exact Eventually.of_forall fun a => reflects _ (by
    have eq := congrFun initial.input_eq (W.point a)
    change D.input (W.point a) = E.input (g.project (W.point a)) at eq
    rw [← eq]
    exact (D.empty_frame initial.2.1).2.2.2 (W.admissible a))

/-- The comparison near the actual pulled-back references follows from
comparison on arbitrary regimes, even after free-input corrections. -/
theorem MatchesAlong.pulled_back {g : Retention E D} (h : g.MatchesAlong)
    {J : Endpoint source} (tail : D.Earlier J) :
    ∀ᶠ a in atTop, g.project (D.inputAt J tail (J.anchors.point a)) ∈ E.field.core.realDomain ∧
      ∀ᶠ y in 𝓝 (D.inputAt J tail (J.anchors.point a)),
        y ∈ D.field.core.realDomain ∧ g.project y ∈ E.field.core.realDomain ∧
        D.input y = E.input (g.project y) ∧ g.matchesAt y := by
  let x := D.inputAt J tail ∘ J.anchors.point
  have inside (a : ℕ) : x a ∈ D.field.core.realDomain :=
    tail.inside _ (J.anchors.admissible a)
  have tracks := tail.tracks_anchors
  obtain ⟨N,hn⟩ := eventually_atTop.mp (tracks.2.2 1 one_pos)
  apply eventually_of_subseq
  intro φ hφ
  let u := fun a => φ (a+N)
  have hu : StrictMono u := hφ.comp (fun _ _ lt => Nat.add_lt_add_right lt _)
  let A' := reindex D.anchors (D.indexAt J tail ∘ u) ((D.indexAt_strictMono tail).comp hu)
  obtain ⟨s,hs,W,eq⟩ := regimeAt_of_free_near A' D.field.core (x ∘ u)
    (fun a => inside _) (tracks.2.1.comp hu.tendsto_atTop)
    (fun a i => (hn _ ((Nat.le_add_left N a).trans (hφ.id_le _)) i).le)
  refine ⟨fun a => s a + N, ?_⟩
  have compare := h W
  rw [eq] at compare
  exact compare

/-- An open ball of agreement at each sufficiently late pulled-back
reference, with the radius allowed to depend on that reference. -/
theorem MatchesAlong.pulled_back_ball {g : Retention E D} (h : g.MatchesAlong)
    {J : Endpoint source} (tail : D.Earlier J) :
    ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ ball (D.inputAt J tail (J.anchors.point a)) ε,
        y ∈ D.field.core.realDomain ∧ g.project y ∈ E.field.core.realDomain ∧
        D.input y = E.input (g.project y) ∧ g.matchesAt y := by
  filter_upwards [h.pulled_back tail] with a ha
  obtain ⟨ε,hε,subset⟩ := Metric.mem_nhds_iff.mp ha.2
  exact ⟨ε,hε,subset⟩

#print axioms Primitive.projectedRegimes_of_input_domain
#print axioms MatchesAlong.pulled_back
#print axioms MatchesAlong.pulled_back_ball

/-- The projection of one refined regime, on a further subsequence, is a
genuine regime of the old chart whenever the local comparison and projected
admission hold along it. -/
theorem projected_regime_of {g : Retention E D} (W : PacketRegimeWitness D.field.core)
    (near : ∀ᶠ a in atTop, g.project (W.point a) ∈ E.field.core.realDomain ∧
      ∀ᶠ x in 𝓝 (W.point a), x ∈ D.field.core.realDomain ∧
        g.project x ∈ E.field.core.realDomain ∧ D.input x = E.input (g.project x) ∧ g.matchesAt x) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt E.field.core (g.project ∘ W.point ∘ s) := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp near
  let shift (a : ℕ) := a+N
  have strict : StrictMono shift := fun _ _ hab => Nat.add_lt_add_right hab _
  let y (a : ℕ) := g.project (W.point (shift a))
  have inside (a : ℕ) : y a ∈ E.field.core.realDomain := (tail _ (Nat.le_add_left _ _)).1
  have scales (a : ℕ) (i : Fin E.m) :
      E.field.core.realScaleFunction (y a) i = W.flag.scale (shift a) (g.node i) := by
    have read := (tail (shift a) (Nat.le_add_left _ _)).2.self_of_nhds.2.2.2.1 i
    rw [RealPacketField.scale_eq_real _ _ (W.admissible _),RealPacketField.scale_eq_real _ _ (inside a)] at read
    rw [← read,D.field.core.realScale_identity _ (W.admissible (shift a)),← W.flag_scale]
  let bg (a : ℕ) := E.field.core.realBackgroundFunction (y a)
  obtain ⟨M,hM,bound⟩ := E.field.core.real_background_bounded
  have compact (a : ℕ) : bg a ∈ closedBall 0 M := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hM.le]
    simp only [Real.norm_eq_abs]
    intro i
    have v := bound (y a) (inside a) i
    rw [E.field.core.realBackground_identity] at v
    simpa only [bg,Complex.norm_real,Real.norm_eq_abs] using v
  obtain ⟨limit,_,t,ht,converges⟩ := (isCompact_closedBall (0 : Space E.m) M).tendsto_subseq compact
  let s := shift ∘ t
  have hs : StrictMono s := strict.comp ht
  let flag : FlagSequence E.F := {
    scale := fun a i => W.flag.scale (s a) (g.node i)
    positive := fun a i => W.flag.positive _ _
    diverges := fun i => (W.flag.diverges (g.node i)).comp hs.tendsto_atTop
    hierarchy := fun i j lt => (W.flag.hierarchy _ _ (g.node.strictMono lt)).comp hs.tendsto_atTop
    background := bg ∘ t
    backgroundLimit := limit
    background_converges := converges
    exact_dependency := by
      intro a i dep
      have eq := Target.dependent E.field.core (y (t a)) (inside (t a)) i dep
      simpa only [s,Function.comp_apply,scales,bg] using eq }
  have sat : Saturated flag := by
    constructor
    · intro i j lt
      rcases W.flag_saturated.1 _ _ (g.node.strictMono lt) with same | separate
      · left
        obtain ⟨⟨N,hN⟩,⟨M,hM⟩⟩ := same
        exact ⟨⟨N,hs.tendsto_atTop.eventually hN⟩,⟨M,hs.tendsto_atTop.eventually hM⟩⟩
      · right
        intro l
        exact hs.tendsto_atTop.eventually (separate l)
    · intro i j idep jfree height
      have jfree' : g.node j ∈ range D.F.freeNode := by
        obtain ⟨v,rfl⟩ := jfree
        exact ⟨g.free v,(g.freeNode v).symm⟩
      have height' : SameHeight (W.flag.reindex s hs) (g.node i) (g.node j) := by
        exact height
      obtain ⟨order,lim⟩ := (W.flag_saturated.reindex s hs).2 _ _ (g.dependent i idep) jfree' height'
      exact ⟨g.node.lt_iff_lt.mp order,lim⟩
  refine ⟨s,hs,⟨⟨fun a => y (t a),fun a => inside (t a),?_,flag,sat,?_,?_⟩,?_⟩⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    have lim := (tendsto_pi_nhds.mp W.ordinary_converges (g.ordinary j)).comp hs.tendsto_atTop
    rw [g.base j] at lim
    simpa [y,s,Function.comp_def,Retention.project] using lim
  · intro a i
    exact (scales (t a) i).symm.trans (E.field.core.realScale_identity _ (inside (t a)) i)
  · intro a i
    rw [E.field.core.realBackground_identity,Complex.ofReal_re]
    rfl
  · rfl

/-- The projection of a refined regime, on a further subsequence,
is a genuine regime of the old chart whenever the local comparison
and projected admission hold. -/
theorem MatchesAlong.projected_regime {g : Retention E D} (h : g.MatchesAlong)
    (W : PacketRegimeWitness D.field.core) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt E.field.core (g.project ∘ W.point ∘ s) :=
  projected_regime_of W (h W)

#print axioms projected_regime_of
#print axioms MatchesAlong.projected_regime

#print axioms Primitive.common_value
#print axioms Primitive.common_scales
#print axioms Primitive.input_eq
#print axioms Primitive.matchesAlong

end Retention

/-- Neighborhoods of selected references alone need not contain other
divergent inputs, even with one positive independent scale. -/
theorem selected_rooms_not_cofinal :
    ∃ U : Set ℝ, IsOpen U ∧
      (∀ a : ℕ, ball (2 * (a : ℝ) + 2) (1/4) ⊆ U) ∧
      Tendsto (fun a : ℕ => 2 * (a : ℝ) + 3) atTop atTop ∧
      ∀ a : ℕ, (2 * (a : ℝ) + 3) ∉ U := by
  let U := ⋃ a : ℕ, ball (2 * (a : ℝ) + 2) (1/4)
  refine ⟨U,isOpen_iUnion fun _ => isOpen_ball,fun a x hx => mem_iUnion.mpr ⟨a,hx⟩,?_,?_⟩
  · exact tendsto_atTop_mono (fun a => by linarith [Nat.cast_nonneg (α := ℝ) a]) tendsto_natCast_atTop_atTop
  · intro a ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    rw [mem_ball,Real.dist_eq,abs_lt] at hj
    rcases le_or_gt j a with le | lt
    · have h : (j : ℝ) ≤ a := by exact_mod_cast le
      linarith [hj.2]
    · have h : (a : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt lt)
      linarith [hj.1]

#print axioms selected_rooms_not_cofinal

end Hilbert16.CleanRoom
