import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Exact uniqueness of the regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y : Endpoint source}

/-- Two points in a sufficiently late small ordinary line segment
through a normalized directional chart cannot have the same regular
derivative coordinate unless their separation is zero. -/
theorem NormalizedDirection.line_unique {parent p : ℕ} {z : Fin Y.n}
    (direction : Y.NormalizedDirection parent z p) (hp : 0 < p)
    {x : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ} (track : Tracks Y.anchors.point Y.b x s)
    (h : ℕ → ℝ) (small : Tendsto h atTop (𝓝 0))
    (segment : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
      coordinateLine (Fin.castAdd Y.k z) (x a) 1 t ∈ Y.field.core.realDomain)
    (equal : ∀ᶠ a in atTop,
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (coordinateLine (Fin.castAdd Y.k z) (x a) 1 (h a)) =
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x a)) :
    ∀ᶠ a in atTop, h a = 0 := by
  let G := (Y.slots (Fin.last Y.d)).value
  let q := Fin.castAdd Y.k z
  let f := ambientJet (List.replicate (p-1) q) G
  by_contra no
  have bad : ∃ᶠ a in atTop, h a ≠ 0 := Filter.not_eventually.mp no
  obtain ⟨sel,hsel,pay⟩ := extraction_of_frequently_atTop ((bad.and_eventually segment).and_eventually equal)
  have read (a : ℕ) : ∃ u ∈ uIcc (0 : ℝ) (h (sel a)),
      ambientJet (List.replicate p q) G (coordinateLine q (x (sel a)) 1 u) = 0 := by
    obtain ⟨⟨nonzero,inside⟩,eq⟩ := pay a
    let line := coordinateLine q (x (sel a)) 1
    have lineAn (u : ℝ) : AnalyticAt ℝ line u := by
      unfold line coordinateLine
      fun_prop
    have dom (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) (h (sel a))) :
        line u ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by
      rw [Y.history.ready.2.2.2 _]
      exact inside u hu
    have cont : ContinuousOn (f ∘ line) (uIcc (0 : ℝ) (h (sel a))) := by
      intro u hu
      exact ((analyticAt_ambientJet ((Y.slots (Fin.last Y.d)).analytic _ (dom u hu))
        (List.replicate (p-1) q)).continuousAt.comp (lineAn u).continuousAt).continuousWithinAt
    have same : (f ∘ line) 0 = (f ∘ line) (h (sel a)) := by
      change f (coordinateLine q (x (sel a)) 1 0) = f (coordinateLine q (x (sel a)) 1 (h (sel a)))
      simpa only [coordinateLine,zero_smul,add_zero] using eq.symm
    have lt : min 0 (h (sel a)) < max 0 (h (sel a)) := by
      by_cases pos : 0 ≤ h (sel a)
      · rw [min_eq_left pos,max_eq_right pos]
        exact lt_of_le_of_ne pos nonzero.symm
      · rw [min_eq_right (le_of_not_ge pos),max_eq_left (le_of_not_ge pos)]
        exact lt_of_not_ge pos
    have ends : (f ∘ line) (min 0 (h (sel a))) = (f ∘ line) (max 0 (h (sel a))) := by
      by_cases positive : 0 ≤ h (sel a)
      · rw [min_eq_left positive,max_eq_right positive]
        exact same
      · rw [min_eq_right (le_of_not_ge positive),max_eq_left (le_of_not_ge positive)]
        exact same.symm
    obtain ⟨u,hu,zero⟩ := exists_deriv_eq_zero lt cont ends
    have interval : u ∈ uIcc (0 : ℝ) (h (sel a)) := ⟨hu.1.le,hu.2.le⟩
    refine ⟨u,interval,?_⟩
    have jet := VisibleCenter.line_derivative f q (x (sel a)) u 1
      (analyticAt_ambientJet ((Y.slots (Fin.last Y.d)).analytic _ (dom u interval))
        (List.replicate (p-1) q))
    rw [iteratedDeriv_one] at jet
    have rep : List.replicate p q = q :: List.replicate (p-1) q := by
      nth_rw 1 [show p = (p-1)+1 by omega,List.replicate_succ]
    rw [rep]
    exact (by
      change ambientJet (List.replicate 1 q) f (coordinateLine q (x (sel a)) 1 u) = 0
      rw [← jet]
      exact zero)
  choose u hu zero using read
  have ulim : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => |h (sel i)|) (fun a => ?_) ?_
    · simpa only [Real.norm_eq_abs,sub_zero] using abs_sub_left_of_mem_uIcc (hu a)
    · simpa only [abs_zero,Function.comp_apply] using (small.comp hsel.tendsto_atTop).abs
  let point (a : ℕ) := coordinateLine q (x (sel a)) 1 (u a)
  have tr : Tracks Y.anchors.point Y.b point (s ∘ sel) := by
    refine ⟨track.1.comp hsel.tendsto_atTop,?_,?_⟩
    · apply tendsto_pi_nhds.mpr
      intro i
      have base := (tendsto_pi_nhds.mp track.2.1 i).comp hsel.tendsto_atTop
      have perturb := ulim.mul_const ((Pi.single q (1 : ℝ) : Space (Y.n+Y.k)) (Fin.castAdd Y.k i))
      have total := base.add perturb
      simpa only [point,coordinateLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,
        Function.comp_apply,zero_mul,add_zero] using total
    · intro ε hε
      filter_upwards [hsel.tendsto_atTop.eventually (track.2.2 ε hε)] with a ha i
      have off : Fin.natAdd Y.n i ≠ q := by
        intro eq
        have read := congrArg Fin.val eq
        simp only [q,Fin.val_castAdd,Fin.val_natAdd] at read
        have := z.isLt
        omega
      simpa only [point,coordinateLine,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne off,
        smul_zero,add_zero,Function.comp_apply] using ha i
  have inside : ∀ᶠ a in atTop, point a ∈ Y.field.core.realDomain :=
    Eventually.of_forall fun a => (pay a).1.2 _ (hu a)
  obtain ⟨g,hg,lim⟩ := direction.top_jet_tracking tr inside
  have ev := lim.eventually_ne hg
  obtain ⟨a,ha⟩ := ev.exists
  exact ha (zero a)

#print axioms NormalizedDirection.line_unique

end Hilbert16.CleanRoom.Endpoint
