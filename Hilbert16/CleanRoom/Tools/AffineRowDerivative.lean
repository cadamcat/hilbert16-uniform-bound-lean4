import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact derivatives of an inserted affine background

A background identity along every regime gives a uniform ordinary
ball on each bounded free neighborhood. Differentiating there reads
the actual affine background and preserves the single-residual
chain's zero or unit derivative. Source:
`04-calculus.tex:1121–1137`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A comparison along every regime gives equality of germs on a
fixed-radius neighborhood of the selected anchors, intersected with
the actual real domain. -/
theorem uniform_germs_of_regimes (A : PacketRegimeWitness C)
    {f g : Space (n+k) → ℝ}
    (test : ∀ W : PacketRegimeWitness C, ∀ᶠ a in atTop, f (W.point a) = g (W.point a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ C.realDomain,
      dist x (A.point a) < r → f =ᶠ[𝓝 x] g := by
  obtain ⟨s,hs,eq⟩ := ordinary_free_box A (fun x => f x = g x) test 1
  let r := min (s/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hs) (by norm_num)
  refine ⟨r,hr,?_⟩
  filter_upwards [eq,A.ordinary_converges.eventually (ball_mem_nhds b (half_pos hs))] with a ha ho x hx hn
  have box : ∀ y ∈ C.realDomain, dist y (A.point a) < r → f y = g y := by
    intro y hy near
    apply ha y hy
    · intro j
      calc dist (y (Fin.castAdd k j)) (b j) ≤
          dist (y (Fin.castAdd k j)) (A.point a (Fin.castAdd k j)) +
            dist (A.point a (Fin.castAdd k j)) (b j) := dist_triangle _ _ _
        _ < r + s/2 := add_lt_add ((dist_le_pi_dist y (A.point a) _).trans_lt near)
          ((dist_le_pi_dist (fun j => A.point a (Fin.castAdd k j)) b j).trans_lt ho)
        _ ≤ s := by have := min_le_left (s/2) (1/2 : ℝ); change r ≤ s/2 at this; linarith
    · intro j
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist y (A.point a) _).trans near.le).trans
        ((min_le_right (s/2) (1/2 : ℝ)).trans (by norm_num))
  filter_upwards [C.realDomain_open.mem_nhds hx,isOpen_ball.mem_nhds hn] with y hy hball
  exact box y hy hball

/-- An affine identity along every regime gives the exact derivative
on the common real room. -/
theorem affine_derivative_of_regimes (A : PacketRegimeWitness C)
    (f : Space (n+k) → ℝ) (c : ℝ) (g : Space (n+k) →L[ℝ] ℝ)
    (test : ∀ W : PacketRegimeWitness C, ∀ᶠ a in atTop, f (W.point a) = c + g (W.point a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ C.realDomain,
      dist x (A.point a) < r → fderiv ℝ f x = g := by
  obtain ⟨r,hr,eq⟩ := uniform_germs_of_regimes A (f := f) (g := fun x => c+g x) test
  refine ⟨r,hr,?_⟩
  filter_upwards [eq] with a ha x hx hn
  rw [(ha x hx hn).fderiv_eq]
  exact (g.hasFDerivAt.const_add c).fderiv

/-- The uniform zero derivative of an actual affine row pays the
precise `noBackgroundEdge` predicate in the chain contract. -/
theorem noBackgroundEdge_of_affine_regimes (A : PacketRegimeWitness C)
    (f : Space (n+k) → ℝ) (c : ℝ) (g : Space (n+k) →L[ℝ] ℝ) (ξ : Fin (n+k))
    (zero : g (Pi.single ξ 1) = 0)
    (test : ∀ W : PacketRegimeWitness C, ∀ᶠ a in atTop, f (W.point a) = c + g (W.point a)) :
    noBackgroundEdge A.point C.realDomain ξ f := by
  obtain ⟨r,hr,eq⟩ := affine_derivative_of_regimes A f c g test
  refine ⟨r,hr,?_⟩
  filter_upwards [eq] with a ha x hx hn
  rw [ha x hx hn,zero]

#print axioms uniform_germs_of_regimes
#print axioms affine_derivative_of_regimes
#print axioms noBackgroundEdge_of_affine_regimes

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {R : FloorPlan I}
  {K : PacketCore U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}

/-- Uniqueness of the ordinary germ transfers a chosen affine
numerical row to the actual row along every retested regime. -/
theorem addedRows.affine_regimes (rows : R.addedRows K) {i : Fin R.extension.scaleCount}
    (fresh : i ∉ range R.extension.oldNode) (dep : i ∉ range R.extension.signature.freeNode)
    (c : ℝ) (g : Space R.extension.ordinaryCount →L[ℝ] ℝ)
    (model : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z,
      Fin.append u z ∈ R.extension.flag.chart → R.extension.flag.backgroundValue i (Fin.append u z) = c + g u) :
    ∀ W : PacketRegimeWitness K, ∀ᶠ a in atTop,
      K.realBackgroundFunction (W.point a) i = c + g (packetOrdinaryInput (W.point a)) := by
  obtain ⟨h,analytic,D,op,base,flag,real⟩ := rows i fresh dep
  have hmodel : AnalyticAt ℝ (fun u => c+g u) R.extension.flag.ordinaryLimit := analyticAt_const.add (g.analyticAt _)
  have germ : h =ᶠ[𝓝 R.extension.flag.ordinaryLimit] (fun u => c+g u) := by
    apply germ_of_flag R.extension.flag analytic hmodel
    filter_upwards [model,op.mem_nhds base] with u hu inside z hz
    have ordinary : packetOrdinaryInput (n := R.extension.ordinaryCount) (k := R.extension.scaleCount)
      (Fin.append u z) = u := funext fun j => Fin.append_left u z j
    have eq := flag _ hz (ordinary.symm ▸ inside)
    rw [ordinary] at eq
    exact eq.symm.trans (hu z hz)
  intro W
  filter_upwards [real W,W.ordinary_converges.eventually germ] with a ha hb
  exact ha.trans hb

#print axioms addedRows.affine_regimes

end Hilbert16.CleanRoom.FloorPlan
