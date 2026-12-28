import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Tools.ComposedSquare
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The room and the forward bound of a composed calculation

A calculation whose input map on the final chart is that of a completed prefix
after a response keeps the room of both: its free domain near the hits is a
power ball in the free inputs which are not inputs of the original problem, and
its ordinary room is the ordinary room of the response. Its physical output
moves by a power of the scale in the free inputs of its start which are not
inputs of the original problem, by the chain rule through the prefix: the
response moves the ordinary inputs of the end of the prefix by such a power in
the free inputs of its own start which are not original, and the prefix moves
its physical output by a power in its own moving coordinates and in the free
inputs of its start which are not original.
Source: `05-elimination.tex:70–98,223–229,413–435,495–526,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem inv_pow_mono {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1) {p q : ℕ} (h : p ≤ q) :
    (w ^ p)⁻¹ ≤ (w ^ q)⁻¹ :=
  inv_anti₀ (pow_pos h0 q) (pow_le_pow_of_le_one h0.le h1 h)

private theorem power_radius {w c c' : ℝ} {p p' : ℕ} (h0 : 0 < w) (h1 : w ≤ 1) (hc : 0 ≤ c)
    (le : c ≤ c') (lp : p' ≤ p) : c * w ^ p ≤ c' * w ^ p' :=
  mul_le_mul le (pow_le_pow_of_le_one h0.le h1 lp) (pow_nonneg h0.le _) (hc.trans le)

section composed

variable {X I E I' D J : Endpoint source} {C : Segment X I E} {S : Segment E I' D} {W : Segment X J D}

/-- The room in the added free inputs of a composed calculation.
Source: `05-elimination.tex:84–98,223–229,495–526`. -/
theorem composed_keepsRoom (hitsS : S.Hits) (frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j))
    {ρC ρS ρW : ℕ → ℝ} (width : ∀ a, C.hitScale ρC (S.index a) = W.hitScale ρW a)
    (widthS : ∀ a, S.hitScale ρS a = W.hitScale ρW a)
    (units : ∀ᶠ a in atTop, 0 < W.hitScale ρW a ∧ W.hitScale ρW a ≤ 1)
    (keepsC : C.KeepsRoom ρC) (keepsS : S.KeepsRoom ρS) : W.KeepsRoom ρW := by
  obtain ⟨cC,pC,hcC,roomC⟩ := keepsC
  obtain ⟨cS,pS,hcS,roomS⟩ := keepsS
  have hc : 0 < min cC cS := lt_min hcC hcS
  refine ⟨min cC cS,max pC pS,hc,?_⟩
  filter_upwards [hitsS.strict.tendsto_atTop.eventually roomC,roomS,units] with a hC hS hu x near frozen old
  have explicitE (j : Fin E.k) : E.field.freeInput (E.anchors.point (S.index a)) j =
      D.field.freeInput (D.anchors.point a) (S.oldFree j) := by
    rw [← hitsS.exact_hit a]
    exact hitsS.explicit _ (D.anchors.admissible a) j
  let A : Space E.k := fun j => D.field.freeInput (D.anchors.point a) (S.oldFree j)
  let Y : Space E.k := fun j => x (S.oldFree j)
  have segS : segment ℝ A Y ⊆ E.field.core.freeDomain := by
    rintro y ⟨s,t,hs,ht,hst,rfl⟩
    have coord (j : Fin E.k) : (s • A + t • Y) j - A j = t * (Y j - A j) := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have hs' : s = 1 - t := by linarith
      rw [hs']
      ring
    apply hC
    · rw [width a]
      refine (dist_pi_lt_iff (mul_pos hcC (pow_pos hu.1 _))).mpr fun j => ?_
      rw [explicitE j,Real.dist_eq]
      change |(s • A + t • Y) j - A j| < _
      rw [coord,abs_mul,abs_of_nonneg ht]
      have dj : |Y j - A j| < cC * W.hitScale ρW a ^ pC := by
        have d := dist_le_pi_dist x (D.field.freeInput (D.anchors.point a)) (S.oldFree j)
        rw [Real.dist_eq] at d
        exact d.trans_lt (near.trans_le (power_radius hu.1 hu.2 hc.le (min_le_left _ _) (le_max_left _ _)))
      calc t * |Y j - A j| ≤ 1 * |Y j - A j| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < _ := by rw [one_mul]; exact dj
    · intro j
      have yA : Y (E.oldFree j) = A (E.oldFree j) := by
        change x (S.oldFree (E.oldFree j)) = D.field.freeInput (D.anchors.point a) (S.oldFree (E.oldFree j))
        rw [S.retained_original j]
        exact frozen j
      have c := coord (E.oldFree j)
      rw [yA,sub_self,mul_zero,sub_eq_zero] at c
      rw [c]
      exact (explicitE (E.oldFree j)).symm
    · let P : Space X.k := fun j => D.field.freeInput (D.anchors.point a) (W.oldFree j)
      let Q : Space X.k := fun j => x (W.oldFree j)
      have startEq : (fun j => E.field.freeInput (E.anchors.point (S.index a)) (C.oldFree j)) = P := by
        funext j
        rw [explicitE]
        change D.field.freeInput (D.anchors.point a) (S.oldFree (C.oldFree j)) =
          D.field.freeInput (D.anchors.point a) (W.oldFree j)
        rw [frees]
      have pointEq : (fun j => (s • A + t • Y) (C.oldFree j)) = s • P + t • Q := by
        funext j
        change s * D.field.freeInput (D.anchors.point a) (S.oldFree (C.oldFree j)) + t * x (S.oldFree (C.oldFree j)) =
          s * D.field.freeInput (D.anchors.point a) (W.oldFree j) + t * x (W.oldFree j)
        rw [frees]
      rw [startEq,pointEq]
      exact ((convex_segment P Q).segment_subset (left_mem_segment ℝ P Q) ⟨s,t,hs,ht,hst,rfl⟩).trans old
  have nearS : dist x (D.field.freeInput (D.anchors.point a)) < cS * S.hitScale ρS a ^ pS := by
    rw [widthS a]
    exact near.trans_le (power_radius hu.1 hu.2 hc.le (min_le_right _ _) (le_max_right _ _))
  exact hS x nearS frozen segS

end composed

/-- A calculation which keeps its room in the added free inputs, and whose
ordinary room at the hits is a power ball, has a power room at its hits with its
own free inputs frozen. Source: `05-elimination.tex:84–98,223–229,413–435`. -/
theorem terminal_room_of_keeps {X J D : Endpoint source} (W : Segment X J D) (hitsW : W.Hits)
    {ρ : ℕ → ℝ} {pwS f : ℕ} {free : Fin f → Fin D.k}
    (roomS : RoomIn D.anchors.point (W.hitScale ρ) pwS (frozenSlice free D.anchors.point)
      D.field.core.realDomain)
    (units : ∀ᶠ a in atTop, 0 < W.hitScale ρ a ∧ W.hitScale ρ a ≤ 1) (keeps : W.KeepsRoom ρ) :
    ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn D.anchors.point (W.hitScale ρ) pw
      (frozenSlice W.oldFree D.anchors.point) D.field.core.realDomain := by
  obtain ⟨cS,hcS,roomS⟩ := roomS
  obtain ⟨cK,pK,hcK,keepK⟩ := keeps
  have hc : 0 < min cS cK := lt_min hcS hcK
  refine ⟨max (max pwS pK) 1,le_max_right _ _,min cS cK,hc,?_⟩
  filter_upwards [roomS,keepK,units] with a hS hK hu x hx
  obtain ⟨hball,hslice⟩ := hx
  have rad : dist x (D.anchors.point a) < min cS cK * W.hitScale ρ a ^ max (max pwS pK) 1 := mem_ball.mp hball
  apply (D.field.core.real_domain_product x).mpr
  constructor
  · let x' : Space (D.n+D.k) :=
      Fin.append (fun j => x (Fin.castAdd D.k j)) (fun j => D.anchors.point a (Fin.natAdd D.n j))
    have close : dist x' (D.anchors.point a) ≤ dist x (D.anchors.point a) := by
      refine (dist_pi_le_iff dist_nonneg).mpr fun l => ?_
      induction l using Fin.addCases with
      | left j =>
        simp only [x',Fin.append_left]
        exact dist_le_pi_dist x (D.anchors.point a) (Fin.castAdd D.k j)
      | right j =>
        simp only [x',Fin.append_right,dist_self]
        exact dist_nonneg
    have inS : x' ∈ region D.anchors.point (W.hitScale ρ) pwS (frozenSlice free D.anchors.point) cS a := by
      refine ⟨mem_ball.mpr (close.trans_lt (rad.trans_le ?_)),?_⟩
      · exact power_radius hu.1 hu.2 hc.le (min_le_left _ _)
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · intro j
        simp only [x',Fin.append_right]
    have ord := ((D.field.core.real_domain_product x').mp (hS inS)).1
    simpa only [x',Fin.append_left] using ord
  · apply hK
    · refine (dist_pi_lt_iff (mul_pos hcK (pow_pos hu.1 _))).mpr fun j => ?_
      exact (dist_le_pi_dist x (D.anchors.point a) (Fin.natAdd D.n j)).trans_lt
        (rad.trans_le (power_radius hu.1 hu.2 hc.le (min_le_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))))
    · intro j
      change x (Fin.natAdd D.n (D.oldFree j)) = D.anchors.point a (Fin.natAdd D.n (D.oldFree j))
      rw [← W.retained_original j]
      exact hslice (X.oldFree j)
    · have eq : (fun j => (fun l => x (Fin.natAdd D.n l)) (W.oldFree j)) =
          X.field.freeInput (X.anchors.point (W.index a)) := by
        funext j
        rw [← hitsW.exact_hit a,hitsW.explicit _ (D.anchors.admissible a) j]
        exact hslice j
      have eqA : (fun j => D.field.freeInput (D.anchors.point a) (W.oldFree j)) =
          X.field.freeInput (X.anchors.point (W.index a)) := by
        funext j
        rw [← hitsW.exact_hit a,hitsW.explicit _ (D.anchors.admissible a) j]
      rw [eq,eqA,segment_same]
      exact singleton_subset_iff.mpr ((X.field.core.real_domain_product _).mp (X.anchors.admissible _)).2

/-- The forward bound of a completed calculation in the ordinary inputs of its
end, read off the forward bound of its square. Every ordinary input of the end
is a moving coordinate. Source: `05-elimination.tex:70–83,649–673`. -/
theorem Layout.ordinary_forward {X I E : Endpoint source} {C : Segment X I E} {r : ℕ}
    (L : Layout C 0 r) (hits : C.Hits) {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers}
    {accuracy : Option ℕ} (bounds : L.Bounds (C.hitScale ρ) order powers accuracy)
    (units : ∀ᶠ a in atTop, 0 < C.hitScale ρ a) :
    ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ᶠ a in atTop, ∀ u : Space (E.n+E.k),
      (∀ l, u l ≠ 0 → ∃ i : Fin E.n, l = Fin.castAdd E.k i) →
      ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a) u‖ ≤
        K * (C.hitScale ρ a ^ power)⁻¹ * ‖u‖ := by
  obtain ⟨c,_,_,K,hc,_,_,hK,near⟩ := bounds
  refine ⟨K,powers.forward 1,hK,?_⟩
  filter_upwards [near,units] with a h hu u supp
  obtain ⟨_,_,fwd,_⟩ := h
  have center : L.anchor a ∈ ball (L.anchor a) (c * C.hitScale ρ a ^ powers.availableSource) :=
    mem_ball_self (mul_pos hc (pow_pos hu _))
  have sq := (fwd _ center 1 le_rfl (by omega)).1
  rw [norm_iteratedFDeriv_one] at sq
  have mem : L.anchor a ∈ L.domain a := by
    change L.assemble a (L.anchor a) ∈ E.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact E.anchors.admissible a
  let w' : Space (X.n+0) := fun i => u (L.perm (Fin.castAdd X.k i))
  have place : L.assembleLinear w' = u := by
    funext p
    obtain ⟨p,rfl⟩ := L.perm.surjective p
    induction p using Fin.addCases with
    | left i => simp [Layout.assembleLinear,w']
    | right j =>
      have zero : u (L.perm (Fin.natAdd (X.n+0) j)) = 0 := by
        by_contra nz
        obtain ⟨i,eq⟩ := supp _ nz
        rw [L.old] at eq
        have val := congrArg Fin.val eq
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        have := i.isLt
        omega
      simp [Layout.assembleLinear]
      exact zero.symm
  have dG : DifferentiableAt ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a) :=
    (coordinateSelector (𝕜 := ℝ) (Fin.castAdd X.k)).differentiableAt.comp _
      (hits.analytic _ (E.anchors.admissible a)).differentiableAt
  have hassemble : HasFDerivAt (L.assemble a) L.assembleLinear (L.anchor a) := by
    have eq : L.assemble a = fun z => L.assemble a 0 + L.assembleLinear z := funext (L.assemble_affine a)
    rw [eq]
    exact L.assembleLinear.hasFDerivAt.const_add _
  have coord (j : Fin X.n) :
      fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a) u j =
        fderiv ℝ (L.square a) (L.anchor a) w' (Fin.castAdd 0 j) := by
    have h₁ : HasFDerivAt (fun z => L.square a z (Fin.castAdd 0 j))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (X.n+0) => ℝ) (Fin.castAdd 0 j)).comp
          (fderiv ℝ (L.square a) (L.anchor a))) (L.anchor a) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (X.n+0) => ℝ) (Fin.castAdd 0 j)).hasFDerivAt.comp _
        (L.square_differentiable mem).hasFDerivAt
    have h₂ : HasFDerivAt (fun z => L.square a z (Fin.castAdd 0 j))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin X.n => ℝ) j).comp
          ((fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a)).comp
            L.assembleLinear)) (L.anchor a) := by
      have eq : (fun z => L.square a z (Fin.castAdd 0 j)) =
          (fun y => X.field.ordinaryInput (C.input y) j) ∘ L.assemble a := by
        funext z
        simp only [Function.comp_apply,Layout.square,Fin.append_left]
        rfl
      rw [eq]
      have hG : HasFDerivAt (fun y => X.field.ordinaryInput (C.input y) j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin X.n => ℝ) j).comp
            (fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a)))
          (L.assemble a (L.anchor a)) := by
        rw [L.assemble_anchor hits]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin X.n => ℝ) j).hasFDerivAt.comp _
          dG.hasFDerivAt
      exact hG.comp _ hassemble
    have same := congrArg (fun T => T w') (h₁.unique h₂)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,place] at same
    exact same.symm
  have normw : ‖w'‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => norm_le_pi_norm u _
  have bound : 0 ≤ K * (C.hitScale ρ a ^ powers.forward 1)⁻¹ * ‖u‖ :=
    mul_nonneg (mul_pos hK (inv_pos.mpr (pow_pos hu _))).le (norm_nonneg u)
  refine (pi_norm_le_iff_of_nonneg bound).mpr fun j => ?_
  rw [coord j]
  calc ‖fderiv ℝ (L.square a) (L.anchor a) w' (Fin.castAdd 0 j)‖
      ≤ ‖fderiv ℝ (L.square a) (L.anchor a) w'‖ := norm_le_pi_norm _ _
    _ ≤ ‖fderiv ℝ (L.square a) (L.anchor a)‖ * ‖w'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * (C.hitScale ρ a ^ powers.forward 1)⁻¹ * ‖u‖ :=
        mul_le_mul sq normw (norm_nonneg _) (mul_pos hK (inv_pos.mpr (pow_pos hu _))).le

section composed

variable {X I E I' D J : Endpoint source} {C : Segment X I E} {S : Segment E I' D} {W : Segment X J D}

set_option maxHeartbeats 1000000 in
/-- The forward bound of a composed calculation in the free inputs of its
start which are not inputs of the original problem, by the chain rule through
the prefix.
Source: `05-elimination.tex:70–83,94–98,793–816`. -/
theorem composed_freeForward (hitsC : C.Hits) (hitsS : S.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, W.input x = C.input (S.input x))
    (frees : ∀ j, W.oldFree j = S.oldFree (C.oldFree j))
    {ρC ρS ρW : ℕ → ℝ} (width : ∀ a, C.hitScale ρC (S.index a) = W.hitScale ρW a)
    (widthS : ∀ a, S.hitScale ρS a = W.hitScale ρW a)
    (units : ∀ᶠ a in atTop, 0 < W.hitScale ρW a ∧ W.hitScale ρW a ≤ 1)
    (ordinary : ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ᶠ a in atTop, ∀ u : Space (E.n+E.k),
      (∀ l, u l ≠ 0 → ∃ i : Fin E.n, l = Fin.castAdd E.k i) →
      ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a) u‖ ≤
        K * (C.hitScale ρC a ^ power)⁻¹ * ‖u‖)
    (forwardC : C.FreeForward ρC) (forwardS : S.FreeForward ρS) : W.FreeForward ρW := by
  obtain ⟨KO,pO,hKO,boundO⟩ := ordinary
  obtain ⟨KC,pC,hKC,boundC⟩ := forwardC
  obtain ⟨KS,pS,hKS,boundS⟩ := forwardS
  refine ⟨KO*KS+KC,pO+pS+pC,by positivity,?_⟩
  filter_upwards [hitsS.strict.tendsto_atTop.eventually boundO,
    hitsS.strict.tendsto_atTop.eventually boundC,boundS,units] with a hO hC hS hu v hv
  have hit : S.input (D.anchors.point a) = E.anchors.point (S.index a) := hitsS.exact_hit a
  have dS : DifferentiableAt ℝ S.input (D.anchors.point a) :=
    (hitsS.analytic _ (D.anchors.admissible a)).differentiableAt
  have dG : DifferentiableAt ℝ (fun y => X.field.ordinaryInput (C.input y)) (S.input (D.anchors.point a)) := by
    rw [hit]
    exact (coordinateSelector (𝕜 := ℝ) (Fin.castAdd X.k)).differentiableAt.comp _
      (hitsC.analytic _ (E.anchors.admissible _)).differentiableAt
  have germ : (fun y => X.field.ordinaryInput (W.input y)) =ᶠ[𝓝 (D.anchors.point a)]
      (fun y => X.field.ordinaryInput (C.input y)) ∘ S.input := by
    filter_upwards [D.field.core.realDomain_open.mem_nhds (D.anchors.admissible a)] with y hy
    simp only [Function.comp_apply,map y hy]
  rw [germ.fderiv_eq,fderiv_comp _ dG dS,ContinuousLinearMap.comp_apply,hit]
  obtain ⟨u,hu_def⟩ : ∃ u, u = fderiv ℝ S.input (D.anchors.point a) v := ⟨_,rfl⟩
  rw [← hu_def]
  let uO : Space (E.n+E.k) := Fin.append (fun i => u (Fin.castAdd E.k i)) 0
  let uF : Space (E.n+E.k) := Fin.append 0 (fun j => u (Fin.natAdd E.n j))
  have split : u = uO + uF := by
    funext l
    induction l using Fin.addCases <;> simp [uO,uF]
  rw [split,map_add]
  have supO : ∀ l, uO l ≠ 0 → ∃ i : Fin E.n, l = Fin.castAdd E.k i := by
    intro l nz
    induction l using Fin.addCases with
    | left i => exact ⟨i,rfl⟩
    | right j => simp [uO] at nz
  have ord : fderiv ℝ (fun y => E.field.ordinaryInput (S.input y)) (D.anchors.point a) v =
      fun i => u (Fin.castAdd E.k i) := by
    have hd : HasFDerivAt (fun y => E.field.ordinaryInput (S.input y))
        ((coordinateSelector (𝕜 := ℝ) (Fin.castAdd E.k)).comp (fderiv ℝ S.input (D.anchors.point a)))
        (D.anchors.point a) :=
      (coordinateSelector (𝕜 := ℝ) (Fin.castAdd E.k)).hasFDerivAt.comp _ dS.hasFDerivAt
    rw [hd.fderiv,hu_def]
    rfl
  have injS : Function.Injective S.oldFree :=
    (Fin.cast_injective S.sameFree).comp S.retention.free.injective
  have injC : Function.Injective C.oldFree :=
    (Fin.cast_injective C.sameFree).comp C.retention.free.injective
  have hvS : ∀ l, v l ≠ 0 → ∃ j : Fin E.k, l = Fin.natAdd D.n (S.oldFree j) ∧ j ∉ range E.oldFree := by
    intro l nz
    obtain ⟨j,eq,fresh⟩ := hv l nz
    refine ⟨C.oldFree j,by rw [eq,frees j],?_⟩
    rintro ⟨r,hr⟩
    exact fresh ⟨r,injC ((C.retained_original r).trans hr)⟩
  have normO : ‖uO‖ ≤ KS * (W.hitScale ρW a ^ pS)⁻¹ * ‖v‖ := by
    have b := hS v hvS
    rw [widthS a,ord] at b
    refine le_trans ?_ b
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
    induction l using Fin.addCases with
    | left i =>
      simp only [uO,Fin.append_left]
      exact norm_le_pi_norm (fun i => u (Fin.castAdd E.k i)) i
    | right j =>
      simp only [uO,Fin.append_right,Pi.zero_apply,norm_zero]
      exact norm_nonneg _
  have supF : ∀ l, uF l ≠ 0 → ∃ j : Fin X.k, l = Fin.natAdd E.n (C.oldFree j) ∧ j ∉ range X.oldFree := by
    intro l nz
    induction l using Fin.addCases with
    | left i => simp [uF] at nz
    | right j =>
      have nz' : v (Fin.natAdd D.n (S.oldFree j)) ≠ 0 := by
        intro zero
        apply nz
        simp only [uF,Fin.append_right]
        rw [hu_def,input_free_derivative hitsS a]
        exact zero
      obtain ⟨j',eq,fresh⟩ := hv _ nz'
      rw [frees j'] at eq
      have same : j = C.oldFree j' := injS (Fin.natAdd_injective _ _ eq)
      exact ⟨j',by rw [same],fresh⟩
  have normF : ‖uF‖ ≤ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
    induction l using Fin.addCases with
    | left i =>
      simp only [uF,Fin.append_left,Pi.zero_apply,norm_zero]
      exact norm_nonneg _
    | right j =>
      simp only [uF,Fin.append_right]
      rw [hu_def,input_free_derivative hitsS a]
      exact norm_le_pi_norm v _
  have partO : ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point (S.index a)) uO‖ ≤
      KO * (W.hitScale ρW a ^ pO)⁻¹ * (KS * (W.hitScale ρW a ^ pS)⁻¹ * ‖v‖) := by
    have b := hO uO supO
    rw [width a] at b
    exact b.trans (mul_le_mul_of_nonneg_left normO (mul_pos hKO (inv_pos.mpr (pow_pos hu.1 _))).le)
  have partF : ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point (S.index a)) uF‖ ≤
      KC * (W.hitScale ρW a ^ pC)⁻¹ * ‖v‖ := by
    have b := hC uF supF
    rw [width a] at b
    exact b.trans (mul_le_mul_of_nonneg_left normF (mul_pos hKC (inv_pos.mpr (pow_pos hu.1 _))).le)
  have e₁ : (W.hitScale ρW a ^ pO)⁻¹ * (W.hitScale ρW a ^ pS)⁻¹ ≤ (W.hitScale ρW a ^ (pO+pS+pC))⁻¹ := by
    rw [← mul_inv,← pow_add]
    exact inv_pow_mono hu.1 hu.2 (by omega)
  have e₂ : (W.hitScale ρW a ^ pC)⁻¹ ≤ (W.hitScale ρW a ^ (pO+pS+pC))⁻¹ := inv_pow_mono hu.1 hu.2 (by omega)
  have nv := norm_nonneg v
  calc _ ≤ ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point (S.index a)) uO‖ +
        ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point (S.index a)) uF‖ :=
        norm_add_le _ _
    _ ≤ KO * (W.hitScale ρW a ^ pO)⁻¹ * (KS * (W.hitScale ρW a ^ pS)⁻¹ * ‖v‖) +
        KC * (W.hitScale ρW a ^ pC)⁻¹ * ‖v‖ := add_le_add partO partF
    _ = KO * KS * ((W.hitScale ρW a ^ pO)⁻¹ * (W.hitScale ρW a ^ pS)⁻¹) * ‖v‖ +
        KC * (W.hitScale ρW a ^ pC)⁻¹ * ‖v‖ := by ring
    _ ≤ KO * KS * (W.hitScale ρW a ^ (pO+pS+pC))⁻¹ * ‖v‖ +
        KC * (W.hitScale ρW a ^ (pO+pS+pC))⁻¹ * ‖v‖ := by
        gcongr KO * KS * ?_ * ‖v‖ + KC * ?_ * ‖v‖
    _ = (KO * KS + KC) * (W.hitScale ρW a ^ (pO+pS+pC))⁻¹ * ‖v‖ := by ring

end composed

#print axioms composed_keepsRoom
#print axioms terminal_room_of_keeps
#print axioms Layout.ordinary_forward
#print axioms composed_freeForward

end Hilbert16.CleanRoom
