import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.SuffixMapAnalytic
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Matched reference corrections in a finite retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def Endpoint.adjustCoordinates (E : Endpoint source) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (room : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) : Endpoint source :=
  (E.history.adjust offset small fixed room).endpoint

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)
  {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
  (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
  (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
  (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
  (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a))

def adjustCoordinates :
    Retention (E.adjustCoordinates old oldSmall oldFixed oldRoom)
      (D.adjustCoordinates new newSmall newFixed newRoom) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- The corrected anchor is still inside an original common product
room of the two stages. Its added free coordinates may have moved.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:138–155,387–400`. -/
def CorrectionRoom (p : Retention E D) (point : ℕ → Space (D.n + D.k)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
    dist (D.field.freeInput (point a)) (D.field.freeInput (D.anchors.point a)) < ε ∧
    ∀ x, dist (D.field.ordinaryInput x) D.b < r →
      dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε →
      x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain ∧
      D.input x = E.input (p.project x) ∧
      (∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i) ∧
      ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)

/-- A pair of corrections with the same retained coordinates
preserves the matched stages when the corrected free coordinates stay
inside the common room. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:138–155,254–269,387–400`. -/
theorem sameStage_adjustCoordinates {sub : ℕ → ℕ} (same : p.SameStage sub)
    (shift : ∀ᶠ a in atTop, p.project (new a) = old (sub a))
    (inside : p.CorrectionRoom newRoom.choose.point) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).SameStage sub := by
  obtain ⟨growth, points, clock, _, arrays⟩ := same
  refine ⟨growth, ?_, clock, ?_, arrays⟩
  · filter_upwards [points, shift] with a hp hs
    change p.project (newRoom.choose.point a) = oldRoom.choose.point (sub a)
    rw [newRoom.choose_spec, oldRoom.choose_spec]
    change p.project (D.anchors.point a + new a) = E.anchors.point (sub a) + old (sub a)
    have add (x y : Space (D.n + D.k)) : p.project (x + y) = p.project x + p.project y := by
      funext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [Retention.project]
    rw [add, hp, hs]
  · obtain ⟨r, hr, room⟩ := inside
    refine ⟨r, hr, ?_⟩
    filter_upwards [room] with a ha
    obtain ⟨ε, hε, close, common⟩ := ha
    let x := D.field.freeInput (D.anchors.point a)
    let y := D.field.freeInput (newRoom.choose.point a)
    change dist y x < ε at close
    refine ⟨ε - dist y x, sub_pos.mpr close, ?_⟩
    intro w ordinary free
    change dist (D.field.freeInput w) y < ε - dist y x at free
    exact common w ordinary ((dist_triangle (D.field.freeInput w) y x).trans_lt (by linarith))

/-- If all current free inputs are unchanged, the matched room is
already a room for the corrected reference. Source: `04-calculus.tex:1121–1135`. -/
theorem correctionRoom_of_fixedFree {sub : ℕ → ℕ} (same : p.SameStage sub)
    (point : ℕ → Space (D.n + D.k))
    (fixed : ∀ a, D.field.freeInput (point a) = D.field.freeInput (D.anchors.point a)) :
    p.CorrectionRoom point := by
  obtain ⟨r, hr, rooms⟩ := same.2.2.2.1
  refine ⟨r, hr, ?_⟩
  filter_upwards [rooms] with a ha
  obtain ⟨ε, positive, common⟩ := ha
  refine ⟨ε, positive, ?_, common⟩
  rw [fixed, dist_self]
  exact positive

#print axioms sameStage_adjustCoordinates

end Retention

private theorem Retention.project_analytic {U V : Endpoint source} (g : Retention U V)
    (x : Space (V.n + V.k)) : AnalyticAt ℝ g.project x := by
  let L : Space (V.n + V.k) →L[ℝ] Space (U.n + U.k) := coordinateSelector g.position
  have eq : (L : Space (V.n + V.k) → Space (U.n + U.k)) = g.project := by
    funext y j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [L, coordinateSelector_apply, Retention.project, Retention.position, Fin.addCases_left,
        Fin.addCases_right, Fin.append_left, Fin.append_right]
  exact eq ▸ L.analyticAt x

private theorem forall₂_imp_of_positions {X Y : Type*} {p q : X → Y → Prop}
    {xs : List X} {ys : List Y} (pair : List.Forall₂ p xs ys)
    (step : ∀ x ∈ xs, ∀ y ∈ ys, p x y → q x y) : List.Forall₂ q xs ys := by
  induction pair with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys one rest ih =>
    exact List.Forall₂.cons (step x List.mem_cons_self y List.mem_cons_self one)
      (ih fun a ha b hb => step a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)
  {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
  (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
  (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
  (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
  (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a))

/-- A matched correction preserves the earlier suffix maps on the
common ordinary and independent free room, including a correction
of a free residual. The analytic identity extends each prefix germ
to the new reference point. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:138–155,254–262,387–400`. -/
theorem chronological_adjustCoordinates {sub : ℕ → ℕ} (same : p.chronological sub)
    (shift : ∀ᶠ a in atTop, p.project (new a) = old (sub a))
    (inside : p.CorrectionRoom newRoom.choose.point) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).chronological sub := by
  refine ⟨p.sameStage_adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom same.1 shift inside,
    same.2.1, ?_⟩
  let past := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id⟩ : Position source (E.n + E.k))
  let future := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id⟩ : Position source (D.n + D.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := same.2.2
  refine ⟨skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map past ++ [⟨E, .adjust, id, id⟩])
    ((Position.append D D.path .adjust id id).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply forall₂_imp_of_positions matchedSteps
    intro I hI J hJ checked
    obtain ⟨g, seq, stage, insert, step, clock, maps⟩ := checked
    refine ⟨g, seq, stage, insert, step, clock, ?_⟩
    change ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (newRoom.choose.point a),
      g.project (J.input x) = I.input (p.project x)
    obtain ⟨r, hr, room⟩ := inside
    have oldNear := D.anchors.ordinary_converges.eventually (ball_mem_nhds D.b hr)
    have newNear := newRoom.choose.ordinary_converges.eventually (ball_mem_nhds D.b hr)
    filter_upwards [room, oldNear, newNear, maps] with a shared uncorrected corrected aligned
    obtain ⟨ε, positive, close, common⟩ := shared
    let U := ball D.b r
    let V := ball (packetFreeInput (D.anchors.point a)) ε
    let W := productSet U V
    have openW : IsOpen W := productSet_open U V isOpen_ball isOpen_ball
    let L : Space (D.n + D.k) →L[ℝ] Space D.n := coordinateSelector (Fin.castAdd D.k)
    let M : Space (D.n + D.k) →L[ℝ] Space D.k := coordinateSelector (Fin.natAdd D.n)
    have convex : Convex ℝ W := by
      change Convex ℝ (L.toLinearMap ⁻¹' U ∩ M.toLinearMap ⁻¹' V)
      exact ((convex_ball _ _).linear_preimage L.toLinearMap).inter
        ((convex_ball _ _).linear_preimage M.toLinearMap)
    have original : D.anchors.point a ∈ W := ⟨uncorrected, mem_ball_self positive⟩
    have insideFree : packetFreeInput (newRoom.choose.point a) ∈ V := close
    have adjusted : newRoom.choose.point a ∈ W := ⟨corrected, insideFree⟩
    have admitted (x : Space (D.n + D.k)) (hx : x ∈ W) :
        x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain :=
      ⟨(common x hx.1 hx.2).1, (common x hx.1 hx.2).2.1⟩
    have lhs : AnalyticOnNhd ℝ (g.project ∘ J.input) W :=
      fun x hx => (g.project_analytic (J.input x)).comp (D.position_analytic (List.mem_of_mem_drop hJ) x (admitted x hx).1)
    have rhs : AnalyticOnNhd ℝ (I.input ∘ p.project) W :=
      fun x hx => (E.position_analytic hI (p.project x) (admitted x hx).2).comp (p.project_analytic x)
    have everywhere := lhs.eqOn_of_preconnected_of_eventuallyEq rhs convex.isPreconnected original aligned
    have near : ∀ᶠ x in 𝓝 (newRoom.choose.point a), x ∈ W := openW.mem_nhds adjusted
    exact near.mono fun _ hx => everywhere hx
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    refine ⟨p, sub, same.1, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, ?_, ?_, ?_⟩
    · simp [Retention.step]
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

#print axioms chronological_adjustCoordinates

end Retention

end Hilbert16.CleanRoom
