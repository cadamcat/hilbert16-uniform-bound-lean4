import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.BoundedFormulaPullback
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.InverseMatrixFormula
import Hilbert16.CleanRoom.Tools.InverseMatrixLimit
import Hilbert16.CleanRoom.Tools.LocalWidthTransport
import Hilbert16.CleanRoom.Tools.RegularDerivativeFormulas
import Hilbert16.CleanRoom.Tools.RegularDerivativeLimits
import Hilbert16.CleanRoom.Tools.RegularInverseReadings
import Hilbert16.CleanRoom.Tools.RegularMatrixNonsingular
import Hilbert16.CleanRoom.Tools.RetestedOrdinaryFormulas
import Hilbert16.CleanRoom.Tools.RetestedWidthTransport
import Hilbert16.CleanRoom.Tools.TransportedWidthCharges
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The exact width on a regular retest

When the old coordinates of the completed chart have a differentiable
left inverse at every point of its real domain, the coordinate map is a
local diffeomorphism there. Its inverse columns are read at every point,
and a differentiated node is differentiable exactly when its pullback is.
The transported width therefore agrees with the prescribed width on the
whole real domain, not only near the regimes.
Source: `04-calculus.tex:187–209,1121–1133`, `05-elimination.tex:184–201,264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Matrix

namespace PacketFormula

variable {d n m k d' n' k' : ℕ}

/-- The transported formula reads the old one at every point of an open
room on which the coordinate map has a differentiable local right
inverse. At a point where a differentiated node is not differentiable,
neither is its pullback, and both derivatives vanish. -/
theorem eval_through_of_local_inverse
    (base : Fin d → PacketFormula d' n' m k')
    (ordinary : Fin n → PacketFormula d' n' m k')
    (inverse : Fin (n+k) → Fin (n'+k') → PacketFormula d' n' m k')
    (B : Fin d → Space (n+k) → ℝ) (Z : Space (n+k) → Space m)
    (B' : Fin d' → Space (n'+k') → ℝ) (Z' : Space (n'+k') → Space m)
    (φ : Space (n'+k') → Space (n+k)) (U : Set (Space (n'+k')))
    (openU : IsOpen U) (diff : ∀ x ∈ U, DifferentiableAt ℝ φ x)
    (bases : ∀ i x, x ∈ U → (base i).eval B' Z' x = B i (φ x))
    (ord : ∀ i x, x ∈ U → (ordinary i).eval B' Z' x = φ x (Fin.castAdd k i))
    (scale : ∀ x ∈ U, Z' x = Z (φ x))
    (inv : ∀ x ∈ U, ∀ i, fderiv ℝ φ x (fun j => (inverse i j).eval B' Z' x) = Pi.single i 1)
    (right : ∀ x ∈ U, ∃ ψ : Space (n+k) → Space (n'+k'), DifferentiableAt ℝ ψ (φ x) ∧ ψ (φ x) = x ∧
      ∀ᶠ y in 𝓝 (φ x), φ (ψ y) = y)
    (f : PacketFormula d n m k) :
    EqOn ((through base ordinary inverse f).eval B' Z') (f.eval B Z ∘ φ) U := by
  have derivRead {g : PacketFormula d n m k} (i : Fin (n+k))
      (hg : EqOn ((through base ordinary inverse g).eval B' Z') (g.eval B Z ∘ φ) U) :
      EqOn ((inverseDirectional (inverse i) (through base ordinary inverse g)).eval B' Z')
        ((inputDerivative i g).eval B Z ∘ φ) U := by
    intro x hx
    rw [eval_inverseDirectional, (hg.eventuallyEq_of_mem (openU.mem_nhds hx)).fderiv_eq,
      Function.comp_apply, eval_inputDerivative]
    by_cases hd : DifferentiableAt ℝ (g.eval B Z) (φ x)
    · rw [fderiv_comp x hd (diff x hx), ContinuousLinearMap.comp_apply, inv x hx i]
    · have hc : ¬ DifferentiableAt ℝ (g.eval B Z ∘ φ) x := by
        intro hc
        obtain ⟨ψ,dψ,image,section'⟩ := right x hx
        have comp : DifferentiableAt ℝ ((g.eval B Z ∘ φ) ∘ ψ) (φ x) :=
          DifferentiableAt.comp (φ x) (by rw [image]; exact hc) dψ
        apply hd
        apply comp.congr_of_eventuallyEq
        filter_upwards [section'] with y hy
        simp only [Function.comp_apply, hy]
      rw [fderiv_zero_of_not_differentiableAt hc, fderiv_zero_of_not_differentiableAt hd]
      simp
  induction f with
  | base i => exact fun x hx => bases i x hx
  | ordinary i => exact fun x hx => ord i x hx
  | const c => exact fun _ _ => rfl
  | monomial γ =>
    intro x hx
    simp only [through,eval,Function.comp_apply,scale x hx]
  | add f g hf hg =>
    intro x hx
    exact congrArg₂ (· + ·) (hf hx) (hg hx)
  | mul f g hf hg =>
    intro x hx
    exact congrArg₂ (· * ·) (hf hx) (hg hx)
  | deriv i g hg =>
    simpa only [through,inputDerivative,Fin.addCases_left] using derivRead (Fin.castAdd k i) hg
  | freeDeriv i g hg =>
    simpa only [through,inputDerivative,Fin.addCases_right] using derivRead (Fin.natAdd n i) hg
  | analytic s G S fs ih =>
    intro x hx
    simp only [through,eval,Function.comp_apply]
    congr 2
    funext i
    exact congrArg Complex.ofReal (ih i hx)

#print axioms eval_through_of_local_inverse

end PacketFormula

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U : Endpoint source} (Q : Segment X J U)

/-- A differentiable left inverse of the old coordinates makes the
derivative of the coordinate map injective. -/
theorem atStart_fderiv_injective (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    {x : Space (U.n+U.k)} (hx : x ∈ U.field.core.realDomain)
    (smooth : DifferentiableAt ℝ back (Q.atStart x)) :
    Function.Injective (fderiv ℝ Q.atStart x) := by
  have diff : DifferentiableAt ℝ Q.atStart x := (Q.earlier.analytic_input x hx).differentiableAt
  have near : back ∘ Q.atStart =ᶠ[𝓝 x] id := by
    filter_upwards [U.field.core.realDomain_open.mem_nhds hx] with y hy
    exact inverse y hy
  have chain : (fderiv ℝ back (Q.atStart x)).comp (fderiv ℝ Q.atStart x) =
      ContinuousLinearMap.id ℝ (Space (U.n+U.k)) := by
    rw [← fderiv_comp x smooth diff, near.fderiv_eq, fderiv_id]
  intro v v' eq
  have hv := congrArg (fun L : Space (U.n+U.k) →L[ℝ] Space (U.n+U.k) => L v) chain
  have hv' := congrArg (fun L : Space (U.n+U.k) →L[ℝ] Space (U.n+U.k) => L v') chain
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hv'
  rw [← hv, ← hv', eq]

/-- A differentiable left inverse of the old coordinates gives a
differentiable local right inverse at each point of the real domain. -/
theorem atStart_local_inverse (dim : J.n+J.k = U.n+U.k) (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    {x : Space (U.n+U.k)} (hx : x ∈ U.field.core.realDomain)
    (smooth : DifferentiableAt ℝ back (Q.atStart x)) :
    ∃ ψ : Space (J.n+J.k) → Space (U.n+U.k), DifferentiableAt ℝ ψ (Q.atStart x) ∧ ψ (Q.atStart x) = x ∧
      ∀ᶠ y in 𝓝 (Q.atStart x), Q.atStart (ψ y) = y := by
  have strict : HasStrictFDerivAt Q.atStart (fderiv ℝ Q.atStart x) x :=
    (Q.earlier.analytic_input x hx).hasStrictFDerivAt
  have inj := Q.atStart_fderiv_injective back inverse hx smooth
  have rank : Module.finrank ℝ (Space (U.n+U.k)) = Module.finrank ℝ (Space (J.n+J.k)) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact dim.symm
  let e : Space (U.n+U.k) ≃L[ℝ] Space (J.n+J.k) :=
    ((fderiv ℝ Q.atStart x : Space (U.n+U.k) →ₗ[ℝ] Space (J.n+J.k)).linearEquivOfInjective
      inj rank).toContinuousLinearEquiv
  have same : (e : Space (U.n+U.k) →L[ℝ] Space (J.n+J.k)) = fderiv ℝ Q.atStart x :=
    ContinuousLinearMap.ext fun _ => rfl
  have strict' : HasStrictFDerivAt Q.atStart (e : Space (U.n+U.k) →L[ℝ] Space (J.n+J.k)) x := by
    rw [same]
    exact strict
  exact ⟨strict'.localInverse Q.atStart e x, strict'.to_localInverse.differentiableAt,
    strict'.localInverse_apply_image, strict'.eventually_right_inverse⟩

set_option backward.isDefEq.respectTransparency false in
/-- The limiting matrix of the regular calculation is nonsingular when a
left inverse of the old coordinates has a bounded derivative at the images
of the anchors. -/
theorem regularDerivativeMatrix_limit_at (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (M : Matrix (Fin (J.n+J.k)) (Fin (J.n+J.k)) ℝ)
    (lim : ∀ i j, Tendsto (U.history.value (Q.regularDerivativeFormula dim ord i j) ∘ U.anchors.point) atTop
      (𝓝 (M i j)))
    (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x) (K : ℝ)
    (bound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (Q.atStart (U.anchors.point a)) ∧
      ‖fderiv ℝ back (Q.atStart (U.anchors.point a))‖ ≤ K) :
    M.det ≠ 0 := by
  let A (a : ℕ) : Matrix (Fin (J.n+J.k)) (Fin (J.n+J.k)) ℝ :=
    fun i j => U.history.value (Q.regularDerivativeFormula dim ord i j) (U.anchors.point a)
  apply determinant_limit_ne_zero A lim K
  filter_upwards [bound] with a hb v
  let x := U.anchors.point a
  have diff := (Q.earlier.analytic_input x (U.anchors.admissible a)).differentiableAt
  have eq : back ∘ Q.atStart =ᶠ[𝓝 x] (id : Space (U.n+U.k) → Space (U.n+U.k)) := by
    filter_upwards [U.field.core.realDomain_open.mem_nhds (U.anchors.admissible a)] with y hy
    exact inverse y hy
  have der := hb.1.hasFDerivAt.comp x diff.hasFDerivAt
  change HasFDerivAt (back ∘ Q.atStart) ((fderiv ℝ back (Q.atStart x)).comp (fderiv ℝ Q.atStart x)) x at der
  have derivative := (der.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_id x)
  have recover := congrArg (fun f : Space (U.n+U.k) →L[ℝ] Space (U.n+U.k) => f (regularColumnCast dim v)) derivative
  change fderiv ℝ back (Q.atStart x) (fderiv ℝ Q.atStart x (regularColumnCast dim v)) = regularColumnCast dim v at recover
  have mv : A a *ᵥ v = fderiv ℝ Q.atStart x (regularColumnCast dim v) :=
    Q.regularDerivativeMatrix_apply dim ord read x (U.anchors.admissible a) v
  calc ‖v‖ = ‖regularColumnCast dim v‖ := (regularColumnCast_norm dim v).symm
    _ = ‖fderiv ℝ back (Q.atStart x) (A a *ᵥ v)‖ := by rw [mv,recover]
    _ ≤ K * ‖A a *ᵥ v‖ := ((fderiv ℝ back (Q.atStart x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic inverse columns of the regular derivative matrix are
admitted, have no negative collected exponent, and read the inverse of
the actual coordinate derivative at every point of the real domain on
which the old coordinates have a differentiable left inverse. -/
theorem regularInverseReadings_exact (calculus : Packages.FormulaPacketClosure source)
    (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    (K : ℝ) (bound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (Q.atStart (U.anchors.point a)) ∧
      ‖fderiv ℝ back (Q.atStart (U.anchors.point a))‖ ≤ K)
    (smooth : ∀ x ∈ U.field.core.realDomain, DifferentiableAt ℝ back (Q.atStart x)) :
    ∃ inv : Fin (J.n+J.k) → Fin (U.n+U.k) → U.Expression,
      (∀ i j, Stage.wellFormed U.slots U.anchors (inv i j)) ∧
      (∀ i j γ, γ ∈ ((inv i j).exposed U.instructions).exponents → 0 ≤ exponentOfCoordinates U.m γ) ∧
      ∀ x ∈ U.field.core.realDomain, ∀ i,
        fderiv ℝ Q.atStart x (fun j => U.history.value (inv i j) x) = Pi.single i 1 := by
  let r := J.n+J.k
  let entry := Q.regularDerivativeFormula dim ord
  have ordAdm (j : Fin J.n) : Stage.wellFormed U.slots U.anchors (ord j) := by
    rcases form j with ⟨i,eq⟩ | ⟨i,eq⟩ <;> rw [eq] <;> trivial
  have adm (i j : Fin r) := Q.regularDerivativeFormula_admissible dim ord ordAdm i j
  have each (i j : Fin r) := Q.regularDerivativeFormula_bounded_limit calculus dim ord form i j
  have bounded (i j : Fin r) := (each i j).1
  choose c limit using fun (i j : Fin r) => (each i j).2
  let M : Matrix (Fin r) (Fin r) ℝ := c
  have nonzero := Q.regularDerivativeMatrix_limit_at dim ord read M limit back inverse K bound
  let z : ComplexSpace (r*r) := fun s => (M (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 : ℂ)
  have matrix : PacketFormula.matrixTuple z = Complex.ofRealHom.mapMatrix M := by
    funext i j
    change (M (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 : ℂ) = (M i j : ℂ)
    rw [Equiv.symm_apply_apply]
  have inside : z ∈ PacketFormula.inverseMatrixDomain r := by
    change (PacketFormula.matrixTuple z).det ≠ 0
    rw [matrix,← Complex.ofRealHom.map_det]
    change (M.det : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr nonzero
  let tuple (x : Space (U.n+U.k)) : ComplexSpace (r*r) :=
    fun s => (U.history.value (entry (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) x : ℂ)
  have common (W : PacketRegimeWitness U.field.core) : Tendsto (tuple ∘ W.point) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (U.formula_limit_every_regime calculus _ (adm _ _) (bounded _ _) (limit _ _) W)
  let inv (i : Fin r) (j : Fin (U.n+U.k)) : U.Expression :=
    PacketFormula.inverseMatrixFormula entry (Fin.cast dim.symm j) i
  refine ⟨inv,fun i j => ?_,fun i j => PacketFormula.inverseMatrixFormula_exposed_nonnegative entry U.instructions
    (fun a b => Q.regularDerivativeFormula_exposed_nonnegative dim ord form a b) _ _,fun x hx i => ?_⟩
  · exact PacketFormula.inverseMatrixFormula_admissible entry _ _ adm bounded z inside (common U.anchors)
  · let A : Matrix (Fin r) (Fin r) ℝ := fun i j => U.history.value (entry i j) x
    have inj := Q.atStart_fderiv_injective back inverse hx (smooth x hx)
    have castInj : Function.Injective (regularColumnCast dim) := by
      intro v v' eq
      have zero : ‖v - v'‖ = 0 := by
        rw [← regularColumnCast_norm dim,map_sub,eq,sub_self,norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp zero)
    have unit : IsUnit A := by
      apply Matrix.mulVec_injective_iff_isUnit.mp
      intro v v' eq
      apply castInj
      apply inj
      rw [← Q.regularDerivativeMatrix_apply dim ord read x hx v,
        ← Q.regularDerivativeMatrix_apply dim ord read x hx v']
      exact eq
    have nz : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp unit).ne_zero
    let v : Space r := fun j => U.history.value (PacketFormula.inverseMatrixFormula entry j i) x
    have column : A *ᵥ v = Pi.single i 1 :=
      PacketFormula.inverseMatrixFormula_column entry i _ _ x A (fun _ _ => rfl) nz
    rw [show A *ᵥ v = fderiv ℝ Q.atStart x (regularColumnCast dim v) from
      Q.regularDerivativeMatrix_apply dim ord read x hx v] at column
    exact column

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The old ordinary readings and a differentiable left inverse of the
old coordinates on the whole real domain transport any prescribed
regular width, with its moderate unit, to a regular width which agrees
with it at every point of the real domain. -/
theorem transport_width_exact (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (dim : J.n+J.k = U.n+U.k)
    (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    (kept : J.AnchorsKept U Q.earlier) (K : ℝ)
    (bound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (Q.atStart (U.anchors.point a)) ∧
      ‖fderiv ℝ back (Q.atStart (U.anchors.point a))‖ ≤ K)
    (smooth : ∀ x ∈ U.field.core.realDomain, DifferentiableAt ℝ back (Q.atStart x)) :
    ∃ v : StageWidth U, HEq v.exponent w.exponent ∧ v.Regular U ∧ v.moderateUnit U ∧
      EqOn (v.current U) (w.current J ∘ Q.atStart) U.field.core.realDomain := by
  obtain ⟨base,baseForm,bases⟩ := Q.initial_slot_formulas
  obtain ⟨inv,invAdm,invPos,invRead⟩ :=
    Q.regularInverseReadings_exact calculus dim ord form read back inverse K bound smooth
  have right : ∀ x ∈ U.field.core.realDomain, ∃ ψ : Space (J.n+J.k) → Space (U.n+U.k),
      DifferentiableAt ℝ ψ (Q.atStart x) ∧ ψ (Q.atStart x) = x ∧
        ∀ᶠ y in 𝓝 (Q.atStart x), Q.atStart (ψ y) = y :=
    fun x hx => Q.atStart_local_inverse dim back inverse hx (smooth x hx)
  have nearRead : ∀ W : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a), ∀ i,
      fderiv ℝ Q.atStart x (fun j => U.history.value (inv i j) x) = Pi.single i 1 :=
    fun W => Eventually.of_forall fun a =>
      Filter.mem_of_superset (U.field.core.realDomain_open.mem_nhds (W.admissible a))
        fun x hx i => invRead x hx i
  have diff : ∀ x ∈ U.field.core.realDomain, DifferentiableAt ℝ Q.atStart x :=
    fun x hx => (Q.earlier.analytic_input x hx).differentiableAt
  have arity := Q.sameFlag
  rcases J with ⟨Tag,M,K₀,N,d,G,c,Y,B,H⟩
  rcases U with ⟨Tag',M',K',N',d',G',c',Z,B',H'⟩
  change M = M' at arity
  subst M'
  let J := H.endpoint
  let U := H'.endpoint
  change Segment X J U at Q
  change StageWidth J at w
  change (Fin (d+1) → PacketFormula (d'+1) N' M K') at base
  change (Fin N → PacketFormula (d'+1) N' M K') at ord
  change (Fin (N+K₀) → Fin (N'+K') → PacketFormula (d'+1) N' M K') at inv
  have baseAdm (i : Fin (d+1)) : Stage.wellFormed Z B' (base i) := by
    obtain ⟨j,_,eq⟩ := baseForm i
    rw [eq]
    trivial
  have ordAdm (i : Fin N) : Stage.wellFormed Z B' (ord i) := by
    rcases form i with ⟨j,eq⟩ | ⟨j,eq⟩ <;> rw [eq] <;> trivial
  let v : StageWidth U := ⟨w.exponent,w.strict,PacketFormula.through base ord inv w.unit⟩
  obtain ⟨regular,width⟩ := H.transport_regular_width H' Q.earlier calculus base ord inv baseAdm ordAdm invAdm
    bases read nearRead w reg
  have moderate : v.moderateUnit U :=
    H.transported_width_moderate H' Q.earlier base ord inv baseForm form invPos w paid kept v regular rfl (width B')
  have scale : ∀ x ∈ (Z 0).core.realDomain, (Z 0).scale x = (Y 0).scale (Q.atStart x) := by
    intro x hx
    obtain ⟨eq,values⟩ := Q.earlier.current
    funext j
    have readj := values x hx j
    change (Y 0).scale (Q.atStart x) (Fin.cast eq j) = (Z 0).scale x j at readj
    have cast : Fin.cast eq j = j := by cases eq; rfl
    rw [cast] at readj
    exact readj.symm
  have unitRead := PacketFormula.eval_through_of_local_inverse base ord inv _ _ _ _ Q.atStart
    (Z 0).core.realDomain (Z 0).core.realDomain_open diff bases read scale invRead right w.unit
  refine ⟨v,HEq.rfl,regular,moderate,fun x hx => ?_⟩
  have hu : H'.value v.unit x = H.value w.unit (Q.atStart x) := unitRead hx
  rw [Function.comp_apply,Width.current_product,Width.current_product]
  change H'.value v.unit x * Real.exp (-(∑ j, exponentCoordinates M (exponentOfCoordinates M w.exponent) j *
      (Z 0).scale x j)) =
    H.value w.unit (Q.atStart x) * Real.exp (-(∑ j, exponentCoordinates M (exponentOfCoordinates M w.exponent) j *
      (Y 0).scale (Q.atStart x) j))
  rw [hu,scale x hx]

#print axioms atStart_fderiv_injective
#print axioms atStart_local_inverse
#print axioms regularDerivativeMatrix_limit_at
#print axioms regularInverseReadings_exact
#print axioms transport_width_exact

end Segment

end Hilbert16.CleanRoom
