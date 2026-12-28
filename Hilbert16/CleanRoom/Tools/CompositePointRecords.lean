import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ChainCompositeJacobian
import Hilbert16.CleanRoom.Tools.ComposedSquareInverse
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RecordsThroughEmbedding
import Hilbert16.CleanRoom.Tools.RowSplitEquiv
/-! # The inverse records of a member read through a chain, at any value of the
old free inputs

A member whose input map is a fixed map of the old chart of a smaller member
applied to the input of the smaller member, and whose independent coordinates
are those of the smaller member through a bijection which inserts the
exogenous block and keeps the old free inputs, is read at a point and given
values of its old free inputs as the smaller member at the read-back values of
its own old free inputs. Placing the moving coordinates of the smaller member
into those of the member, the square of the member is the square of the
smaller member followed by a map of its physical block, the exogenous block
kept. When the records of the member are a fixed function of the input of the
smaller member plus a linear map of the records of the smaller member, the
inverse records of the member are at most those of the smaller member times
the norm of that map, and the square of the smaller member is invertible where
that of the member is. Source: `05-elimination.tex:84–98,352–383,495–526,793–816,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

variable {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ}

theorem assembleAt_add (L : Layout C e r) (g : Space X.k) (z w : Space (X.n + e)) :
    L.assembleAt g (z + w) = L.assembleAt g z + L.assembleLinear w := by
  funext i
  obtain ⟨p, rfl⟩ := L.perm.surjective i
  induction p using Fin.addCases <;> simp [assembleAt, assembleLinear]

theorem assembleAt_readBack (L : Layout C e r) (x : Space (E.n + E.k)) :
    L.assembleAt (fun j => x (Fin.natAdd E.n (C.oldFree j))) (fun p => x (L.perm (Fin.castAdd X.k p))) = x := by
  funext i
  obtain ⟨p, rfl⟩ := L.perm.surjective i
  induction p using Fin.addCases with
  | left p => simp only [assembleAt, Equiv.symm_apply_apply, Fin.append_left]
  | right j =>
    simp only [assembleAt, Equiv.symm_apply_apply, Fin.append_right]
    rw [L.old j]

end Layout

/-- A map into a block followed by the exogenous block is differentiable where
its first block is. -/
theorem differentiableAt_append_unknown {N M' e : ℕ} {a : Space (M' + e) → Space N} {w : Space (M' + e)}
    (ha : DifferentiableAt ℝ a w) :
    DifferentiableAt ℝ (fun w => (Fin.append (a w) (unknownBlock w) : Space (N + e))) w := by
  refine differentiableAt_pi.mpr fun i => ?_
  induction i using Fin.addCases with
  | left i₀ =>
    simp only [Fin.append_left]
    exact differentiableAt_pi.mp ha i₀
  | right ξ =>
    simp only [Fin.append_right, unknownBlock]
    exact differentiableAt_apply _ _

/-- The derivative of a map of the physical block which keeps the exogenous
block. -/
theorem hasFDerivAt_appendMap {N N' e : ℕ} (ψ : Space N → Space N') (y : Space (N + e))
    (dψ : DifferentiableAt ℝ ψ (sourceBlock y)) :
    ∃ J : Space (N + e) →L[ℝ] Space (N' + e), HasFDerivAt (appendMap (e := e) ψ) J y ∧
      ∀ v, J v = Fin.append (fderiv ℝ ψ (sourceBlock y) (sourceBlock v)) (unknownBlock v) := by
  let pack := (appendCoordinates N e).toContinuousLinearEquiv
  let pack' := (appendCoordinates N' e).toContinuousLinearEquiv
  let first := fst ℝ (Space N) (Space e) ∘L pack.symm.toContinuousLinearMap
  let second := snd ℝ (Space N) (Space e) ∘L pack.symm.toContinuousLinearMap
  let D := fderiv ℝ ψ (sourceBlock y)
  let J := pack'.toContinuousLinearMap ∘L (D ∘L first).prod second
  have src : (fun x : Space (N + e) => sourceBlock x) = first := by
    funext x i
    rfl
  have unk : (fun x : Space (N + e) => unknownBlock x) = second := by
    funext x i
    rfl
  have form : appendMap (e := e) ψ = fun x => pack' (ψ (first x), second x) := by
    funext x
    change Fin.append (ψ (sourceBlock x)) (unknownBlock x) = Fin.append (ψ (first x)) (second x)
    rw [show sourceBlock x = first x from congrFun src x, show unknownBlock x = second x from congrFun unk x]
  refine ⟨J, ?_, fun v => ?_⟩
  · rw [form]
    have hψ : HasFDerivAt ψ D (first y) := by
      change HasFDerivAt ψ (fderiv ℝ ψ (sourceBlock y)) (first y)
      rw [show sourceBlock y = first y from congrFun src y]
      exact (show DifferentiableAt ℝ ψ (first y) from (congrFun src y) ▸ dψ).hasFDerivAt
    exact pack'.toContinuousLinearMap.hasFDerivAt.comp y
      ((hψ.comp y first.hasFDerivAt).prodMk second.hasFDerivAt)
  · change Fin.append (D (first v)) (second v) = _
    rw [show first v = sourceBlock v from (congrFun src v).symm,
      show second v = unknownBlock v from (congrFun unk v).symm]

/-- The physical block as a linear map. -/
def sourceLinear (N e : ℕ) : Space (N + e) →L[ℝ] Space N :=
  fst ℝ (Space N) (Space e) ∘L (appendCoordinates N e).toContinuousLinearEquiv.symm.toContinuousLinearMap

theorem sourceLinear_apply {N e : ℕ} (w : Space (N + e)) : sourceLinear N e w = sourceBlock w := by
  funext i
  rfl

section chain

variable {X J₁ D K E : Endpoint source} {V : Segment X J₁ E} {S : Segment D K E} {e r r' : ℕ}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse records of a member read through a chain after a smaller
member, at any point and values of its old free inputs at which its square is
invertible, are at most those of the smaller member at the read-back values of
its old free inputs, times the norm of the map of the records. -/
theorem Layout.composite_point_records (M : Layout V e r) (L' : Layout S e r') (hitsS : S.Hits)
    (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) {φ : Fin X.k → Fin D.k}
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (perm : M.perm = (insertBijection e Q).trans L'.perm)
    (Θ : Space (D.n + D.k) → Space (X.n + X.k))
    (map : ∀ x ∈ E.field.core.realDomain, V.input x = Θ (S.input x))
    (dΘ : ∀ x ∈ E.field.core.realDomain, DifferentiableAt ℝ Θ (S.input x))
    (H : Space (D.n + D.k) → Space r) (dH : ∀ x ∈ E.field.core.realDomain, DifferentiableAt ℝ H (S.input x))
    (Pm : Space r' →L[ℝ] Space r)
    (recs : ∀ x ∈ E.field.core.realDomain, M.record x = H (S.input x) + Pm (L'.record x))
    (g : Space X.k) (z : Space (X.n + e)) (inside : M.assembleAt g z ∈ E.field.core.realDomain)
    (inv : (fderiv ℝ (M.squareAt g) z).IsInvertible) :
    (fderiv ℝ (L'.squareAt (fun j => M.assembleAt g z (Fin.natAdd E.n (S.oldFree j))))
        (fun p => M.assembleAt g z (L'.perm (Fin.castAdd D.k p)))).IsInvertible ∧
      ‖M.pointRecords g z‖ ≤ ‖Pm‖ * ‖L'.pointRecords (fun j => M.assembleAt g z (Fin.natAdd E.n (S.oldFree j)))
        (fun p => M.assembleAt g z (L'.perm (Fin.castAdd D.k p)))‖ := by
  have free : ∀ j : Fin X.k, D.n ≤ (Q (Fin.natAdd X.n j)).val := fun j => by
    rw [Qfree j, Fin.val_natAdd]
    omega
  set x₀ := M.assembleAt g z with hx₀
  set g' : Space D.k := fun j => x₀ (Fin.natAdd E.n (S.oldFree j)) with hg'
  set z' : Space (D.n + e) := fun p => x₀ (L'.perm (Fin.castAdd D.k p)) with hz'
  have back : L'.assembleAt g' z' = x₀ := L'.assembleAt_readBack x₀
  let pl : Space (D.n + e) →L[ℝ] Space (X.n + e) := CoordinateSplit.place e Q
  let pt : Space (D.n + e) → Space (E.n + E.k) := fun v => x₀ + L'.assembleLinear v
  have shiftM : ∀ v, M.assembleAt g (z + pl v) = pt v := by
    intro v
    rw [M.assembleAt_add]
    change x₀ + M.assembleLinear (CoordinateSplit.place e Q v) = x₀ + L'.assembleLinear v
    rw [assembleLinear_place M L' Q Qfree perm]
  have shiftL : ∀ v, L'.assembleAt g' (z' + v) = pt v := by
    intro v
    rw [L'.assembleAt_add, back]
  have pt0 : pt 0 = x₀ := by
    change x₀ + L'.assembleLinear 0 = x₀
    rw [map_zero, add_zero]
  have open0 : ∀ᶠ v in 𝓝 (0 : Space (D.n + e)), pt v ∈ E.field.core.realDomain := by
    have cont : Continuous pt := continuous_const.add L'.assembleLinear.continuous
    have mem : pt 0 ∈ E.field.core.realDomain := by
      rw [pt0]
      exact inside
    exact cont.continuousAt.preimage_mem_nhds (E.field.core.realDomain_open.mem_nhds mem)
  -- the old free inputs of the smaller member at the shifted points
  have freeAt : ∀ v j, pt v (Fin.natAdd E.n (S.oldFree j)) = g' j := by
    intro v j
    rw [← L'.old j, ← shiftL v]
    simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_right]
  have split : ∀ v, pt v ∈ E.field.core.realDomain →
      S.input (pt v) = Fin.append (D.field.ordinaryInput (S.input (pt v))) g' := by
    intro v hv
    funext d
    induction d using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rfl
    | right j =>
      rw [Fin.append_right]
      have read := hitsS.explicit _ hv j
      change S.input (pt v) (Fin.natAdd D.n j) = pt v (Fin.natAdd E.n (S.oldFree j)) at read
      rw [read, freeAt]
  have exoEq : ∀ ξ : Fin e, z' (Fin.natAdd D.n ξ) = z (Fin.natAdd X.n ξ) := by
    intro ξ
    have hp : L'.perm (Fin.castAdd D.k (Fin.natAdd D.n ξ)) = M.perm (Fin.castAdd X.k (Fin.natAdd X.n ξ)) := by
      rw [perm, Equiv.trans_apply, insertBijection_exogenous]
    change M.assembleAt g z (L'.perm (Fin.castAdd D.k (Fin.natAdd D.n ξ))) = _
    rw [hp]
    simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_left]
  have unkEq : ∀ v, unknownBlock (z + pl v) = unknownBlock (z' + v) := by
    intro v
    funext ξ
    change z (Fin.natAdd X.n ξ) + CoordinateSplit.place e Q v (Fin.natAdd X.n ξ) =
      z' (Fin.natAdd D.n ξ) + v (Fin.natAdd D.n ξ)
    rw [CoordinateSplit.place_right, exoEq]
  -- the maps of the physical block
  let Λf : Space D.n → Space X.n := fun u => X.field.ordinaryInput (Θ (Fin.append u g'))
  let Hg : Space D.n → Space r := fun u => H (Fin.append u g')
  have srcL : ∀ w, sourceBlock (L'.squareAt g' w) = D.field.ordinaryInput (S.input (L'.assembleAt g' w)) :=
    fun w => funext fun i => Fin.append_left _ _ i
  have unkL : ∀ w, unknownBlock (L'.squareAt g' w) = unknownBlock w :=
    fun w => funext fun ξ => Fin.append_right _ _ ξ
  have splitPt : Fin.append (sourceBlock (L'.squareAt g' z')) g' = S.input x₀ := by
    have s0 := split 0 (by rw [pt0]; exact inside)
    rw [pt0] at s0
    rw [srcL, back]
    exact s0.symm
  -- differentiability
  have coords : ∀ {a d : ℕ} (f : Fin d → Fin a) (y : Space a),
      DifferentiableAt ℝ (fun x : Space a => (fun j => x (f j) : Space d)) y :=
    fun f y => differentiableAt_pi.mpr fun j => differentiableAt_apply _ _
  have dS : DifferentiableAt ℝ S.input x₀ := (hitsS.analytic x₀ inside).differentiableAt
  have appendAff : ∀ u₀ : Space D.n, HasFDerivAt (fun u : Space D.n => (Fin.append u g' : Space (D.n + D.k)))
      ((appendCoordinates D.n D.k).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (ContinuousLinearMap.id ℝ (Space D.n)).prod 0) u₀ := by
    intro u₀
    exact (appendCoordinates D.n D.k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u₀
      ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const g' u₀))
  have dΛ : DifferentiableAt ℝ Λf (sourceBlock (L'.squareAt g' z')) := by
    have dΘ' : DifferentiableAt ℝ Θ (Fin.append (sourceBlock (L'.squareAt g' z')) g') := by
      rw [splitPt]
      exact dΘ x₀ inside
    have hA : DifferentiableAt ℝ (fun u : Space D.n => (Fin.append u g' : Space (D.n + D.k)))
        (sourceBlock (L'.squareAt g' z')) := (appendAff _).differentiableAt
    have h2 : DifferentiableAt ℝ (fun u : Space D.n => Θ (Fin.append u g')) (sourceBlock (L'.squareAt g' z')) :=
      DifferentiableAt.comp (g := Θ) (f := fun u : Space D.n => (Fin.append u g' : Space (D.n + D.k))) _ dΘ' hA
    exact DifferentiableAt.comp (g := X.field.ordinaryInput) _ (coords (Fin.castAdd X.k) _) h2
  have dHg : DifferentiableAt ℝ Hg (sourceBlock (L'.squareAt g' z')) := by
    have dH' : DifferentiableAt ℝ H (Fin.append (sourceBlock (L'.squareAt g' z')) g') := by
      rw [splitPt]
      exact dH x₀ inside
    have hA : DifferentiableAt ℝ (fun u : Space D.n => (Fin.append u g' : Space (D.n + D.k)))
        (sourceBlock (L'.squareAt g' z')) := (appendAff _).differentiableAt
    exact DifferentiableAt.comp (g := H) (f := fun u : Space D.n => (Fin.append u g' : Space (D.n + D.k))) _ dH' hA
  have dVin : DifferentiableAt ℝ V.input x₀ := by
    have eq : (fun x => Θ (S.input x)) =ᶠ[𝓝 x₀] V.input := by
      filter_upwards [E.field.core.realDomain_open.mem_nhds inside] with x hx
      exact (map x hx).symm
    exact ((dΘ x₀ inside).comp x₀ dS).congr_of_eventuallyEq eq.symm
  have affM : ∀ w, M.assembleAt g w = M.assembleAt g 0 + M.assembleLinear w := fun w => by
    rw [← M.assembleAt_add, zero_add]
  have affL : ∀ w, L'.assembleAt g' w = L'.assembleAt g' 0 + L'.assembleLinear w := fun w => by
    rw [← L'.assembleAt_add, zero_add]
  have dAM : DifferentiableAt ℝ (M.assembleAt g) z := by
    rw [funext affM]
    exact (differentiableAt_const _).add M.assembleLinear.differentiableAt
  have dAL : DifferentiableAt ℝ (L'.assembleAt g') z' := by
    rw [funext affL]
    exact (differentiableAt_const _).add L'.assembleLinear.differentiableAt
  have dσ : DifferentiableAt ℝ (M.squareAt g) z := by
    have h1 : DifferentiableAt ℝ (fun w => V.input (M.assembleAt g w)) z :=
      DifferentiableAt.comp (g := V.input) z dVin dAM
    have inner : DifferentiableAt ℝ (fun w => X.field.ordinaryInput (V.input (M.assembleAt g w))) z :=
      DifferentiableAt.comp (g := X.field.ordinaryInput) z (coords (Fin.castAdd X.k) _) h1
    exact differentiableAt_append_unknown inner
  have dσ' : DifferentiableAt ℝ (L'.squareAt g') z' := by
    have inner : DifferentiableAt ℝ (fun w => D.field.ordinaryInput (S.input (L'.assembleAt g' w))) z' := by
      have dS' : DifferentiableAt ℝ S.input (L'.assembleAt g' z') := by
        rw [back]
        exact dS
      have h1 : DifferentiableAt ℝ (fun w => S.input (L'.assembleAt g' w)) z' :=
        DifferentiableAt.comp (g := S.input) z' dS' dAL
      exact DifferentiableAt.comp (g := D.field.ordinaryInput) z' (coords (Fin.castAdd D.k) _) h1
    exact differentiableAt_append_unknown inner
  have dout : DifferentiableAt ℝ (M.outputAt g) z := by
    have hrec : DifferentiableAt ℝ M.record x₀ :=
      DifferentiableAt.comp (g := fun y : Space (J₁.n + J₁.k) => (fun j => y (M.records j) : Space r)) x₀
        (coords M.records _) ((V.earlier.analytic_input x₀ inside).differentiableAt)
    exact DifferentiableAt.comp (g := M.record) z hrec dAM
  have dout' : DifferentiableAt ℝ (L'.outputAt g') z' := by
    have hrec : DifferentiableAt ℝ L'.record (L'.assembleAt g' z') := by
      rw [back]
      exact DifferentiableAt.comp (g := fun y : Space (K.n + K.k) => (fun j => y (L'.records j) : Space r')) x₀
        (coords L'.records _) ((S.earlier.analytic_input x₀ inside).differentiableAt)
    exact DifferentiableAt.comp (g := L'.record) z' hrec dAL
  -- the shifts
  have shiftHas : HasFDerivAt (fun v : Space (D.n + e) => z + pl v) pl 0 := pl.hasFDerivAt.const_add z
  have shiftHas' : HasFDerivAt (fun v : Space (D.n + e) => z' + v) (ContinuousLinearMap.id ℝ _) 0 :=
    (hasFDerivAt_id (0 : Space (D.n + e))).const_add z'
  have z0 : z + pl 0 = z := by rw [map_zero, add_zero]
  have z0' : z' + (0 : Space (D.n + e)) = z' := add_zero z'
  -- the square
  obtain ⟨J, hJ, Japply⟩ := hasFDerivAt_appendMap Λf (L'.squareAt g' z') dΛ
  have left : HasFDerivAt (fun v => M.squareAt g (z + pl v)) (fderiv ℝ (M.squareAt g) z ∘L pl) 0 := by
    have h : HasFDerivAt (M.squareAt g) (fderiv ℝ (M.squareAt g) z) (z + pl 0) := by
      rw [z0]
      exact dσ.hasFDerivAt
    exact h.comp 0 shiftHas
  have right : HasFDerivAt (fun v => appendMap (e := e) Λf (L'.squareAt g' (z' + v)))
      (J ∘L (fderiv ℝ (L'.squareAt g') z' ∘L ContinuousLinearMap.id ℝ _)) 0 := by
    have h : HasFDerivAt (L'.squareAt g') (fderiv ℝ (L'.squareAt g') z') (z' + 0) := by
      rw [z0']
      exact dσ'.hasFDerivAt
    have hJ' : HasFDerivAt (appendMap (e := e) Λf) J (L'.squareAt g' (z' + 0)) := by
      rw [z0']
      exact hJ
    exact hJ'.comp 0 (h.comp 0 shiftHas')
  have eqSq : (fun v => M.squareAt g (z + pl v)) =ᶠ[𝓝 0]
      (fun v => appendMap (e := e) Λf (L'.squareAt g' (z' + v))) := by
    filter_upwards [open0] with v hv
    change Fin.append (X.field.ordinaryInput (V.input (M.assembleAt g (z + pl v)))) (unknownBlock (z + pl v)) =
      Fin.append (Λf (sourceBlock (L'.squareAt g' (z' + v)))) (unknownBlock (L'.squareAt g' (z' + v)))
    rw [unkL, ← unkEq, srcL, shiftM, shiftL, map _ hv]
    change Fin.append (X.field.ordinaryInput (Θ (S.input (pt v)))) _ =
      Fin.append (X.field.ordinaryInput (Θ (Fin.append (D.field.ordinaryInput (S.input (pt v))) g'))) _
    rw [← split v hv]
  have sqEq : fderiv ℝ (M.squareAt g) z ∘L pl = J ∘L (fderiv ℝ (L'.squareAt g') z' ∘L ContinuousLinearMap.id ℝ _) :=
    left.unique (right.congr_of_eventuallyEq eqSq)
  have sq : ∀ v, fderiv ℝ (M.squareAt g) z (pl v) =
      Fin.append (fderiv ℝ Λf (sourceBlock (L'.squareAt g' z')) (sourceBlock (fderiv ℝ (L'.squareAt g') z' v)))
        (unknownBlock (fderiv ℝ (L'.squareAt g') z' v)) := by
    intro v
    have h := congrArg (fun f => f v) sqEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [h, Japply]
  -- the records
  have leftO : HasFDerivAt (fun v => M.outputAt g (z + pl v)) (fderiv ℝ (M.outputAt g) z ∘L pl) 0 := by
    have h : HasFDerivAt (M.outputAt g) (fderiv ℝ (M.outputAt g) z) (z + pl 0) := by
      rw [z0]
      exact dout.hasFDerivAt
    exact h.comp 0 shiftHas
  have rightO : HasFDerivAt (fun v => Hg (sourceBlock (L'.squareAt g' (z' + v))) + Pm (L'.outputAt g' (z' + v)))
      ((fderiv ℝ Hg (sourceBlock (L'.squareAt g' z')) ∘L
          (sourceLinear D.n e ∘L (fderiv ℝ (L'.squareAt g') z' ∘L ContinuousLinearMap.id ℝ _))) +
        Pm ∘L (fderiv ℝ (L'.outputAt g') z' ∘L ContinuousLinearMap.id ℝ _)) 0 := by
    have hσ : HasFDerivAt (L'.squareAt g') (fderiv ℝ (L'.squareAt g') z') (z' + 0) := by
      rw [z0']
      exact dσ'.hasFDerivAt
    have ho : HasFDerivAt (L'.outputAt g') (fderiv ℝ (L'.outputAt g') z') (z' + 0) := by
      rw [z0']
      exact dout'.hasFDerivAt
    have hsrc : HasFDerivAt (fun v => sourceBlock (L'.squareAt g' (z' + v)))
        (sourceLinear D.n e ∘L (fderiv ℝ (L'.squareAt g') z' ∘L ContinuousLinearMap.id ℝ _)) 0 := by
      have h := (sourceLinear D.n e).hasFDerivAt.comp 0 (hσ.comp 0 shiftHas')
      exact h.congr_fderiv rfl |>.congr_of_eventuallyEq (Eventually.of_forall fun v => (sourceLinear_apply _).symm)
    have hH : HasFDerivAt Hg (fderiv ℝ Hg (sourceBlock (L'.squareAt g' z')))
        (sourceBlock (L'.squareAt g' (z' + 0))) := by
      rw [z0']
      exact dHg.hasFDerivAt
    exact (hH.comp 0 hsrc).add (Pm.hasFDerivAt.comp 0 (ho.comp 0 shiftHas'))
  have eqO : (fun v => M.outputAt g (z + pl v)) =ᶠ[𝓝 0]
      (fun v => Hg (sourceBlock (L'.squareAt g' (z' + v))) + Pm (L'.outputAt g' (z' + v))) := by
    filter_upwards [open0] with v hv
    change M.record (M.assembleAt g (z + pl v)) =
      H (Fin.append (sourceBlock (L'.squareAt g' (z' + v))) g') + Pm (L'.record (L'.assembleAt g' (z' + v)))
    rw [srcL, shiftM, shiftL, recs _ hv, ← split v hv]
  have outEq := leftO.unique (rightO.congr_of_eventuallyEq eqO)
  have out : ∀ v, fderiv ℝ (M.outputAt g) z (pl v) =
      Pm (fderiv ℝ (L'.outputAt g') z' v) +
        fderiv ℝ Hg (sourceBlock (L'.squareAt g' z')) (sourceBlock (fderiv ℝ (L'.squareAt g') z' v)) := by
    intro v
    have h := congrArg (fun f => f v) outEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply,
      sourceLinear_apply] at h
    rw [h, add_comm]
  have injE : Function.Injective pl := by
    intro u w h
    have hu := CoordinateSplit.read_place (free := free) u
    have hw := CoordinateSplit.read_place (free := free) w
    change CoordinateSplit.place e Q u = CoordinateSplit.place e Q w at h
    rw [← hu, ← hw, h]
  exact inverse_records_through_norm _ _ _ _ pl _ _ Pm inv injE sq out

end chain

#print axioms Layout.assembleAt_add
#print axioms Layout.assembleAt_readBack
#print axioms differentiableAt_append_unknown
#print axioms hasFDerivAt_appendMap
#print axioms sourceLinear_apply
#print axioms Layout.composite_point_records

end Hilbert16.CleanRoom
