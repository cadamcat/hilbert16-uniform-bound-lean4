import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.TrackedLinearSystem
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationNumerics.Blocks
/-! # Transport of an ordinary partial through one chart map

The limiting background at the initial chart is ordinary analytic.
On every subsequent chart, compose the derivative of the earlier
background with the current ordinary column. The chain rule only
uses identities on the open real domain of that chart.
Source: `04-calculus.tex:93–122,197–221,561–586`, `05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.TrackedPartial

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T T' : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {C : PacketCore T F n b} {B : PacketRegimeWitness C} {i : Fin m}
  {D : PacketCore T' F l c} {A : PacketRegimeWitness D}

theorem initial (frame : FramedAt C B) : TrackedPartial B i := by
  obtain ⟨G, _, _, _, _, sub, eq⟩ := frame
  let f := fun u => G.background u i
  have smooth : AnalyticOnNhd ℝ f G.ordinaryDomain :=
    fun u hu => analyticAt_pi_iff.mp (G.background_analytic u hu) i
  have atBase := smooth b G.ordinary_contains
  intro j
  refine ⟨fderiv ℝ f b (Pi.single j 1), ?_⟩
  intro y s tr inside
  have hd : ContinuousAt (fderiv ℝ f) b :=
    (atBase.contDiffAt (n := 1)).continuousAt_fderiv (by simp)
  have lim := tendsto_linear_action (hd.tendsto.comp tr.2.1)
    (tendsto_const_nhds (x := (Pi.single j 1 : Space n)))
  refine lim.congr' ?_
  filter_upwards [inside] with t ht
  have same : (fun x => C.realBackgroundFunction x i) =ᶠ[𝓝 (y t)] f ∘ srcProj n k := by
    filter_upwards [C.realDomain_open.mem_nhds ht] with x hx
    exact congrFun (eq x hx).2 i
  have df : DifferentiableAt ℝ f (srcProj n k (y t)) :=
    (smooth _ (sub ht).1).differentiableAt
  have proj : srcProj n k (Pi.single (Fin.castAdd k j) 1) = Pi.single j 1 := by
    rw [← source_single j k, srcIncl_apply, srcProj_apply, sourceBlock_append]
  rw [same.fderiv_eq, (df.hasFDerivAt.comp _ (srcProj n k).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, proj]
  rfl

theorem pull (h : TrackedPartial B i) (dep : i ∉ range F.freeNode)
    (f : Space (l + k) → Space (n + k))
    (diff : ∀ x ∈ D.realDomain, DifferentiableAt ℝ f x)
    (old : ∀ x ∈ D.realDomain, f x ∈ C.realDomain)
    (scale : ∀ x ∈ D.realDomain, D.realScaleFunction x = C.realScaleFunction (f x))
    (track : ∀ {y : ℕ → Space (l + k)} {s : ℕ → ℕ}, Tracks A.point c y s →
      (∀ᶠ t in atTop, y t ∈ D.realDomain) → ∃ u, Tracks B.point b (f ∘ y) u)
    (columns : ∀ j : Fin l, ∃ w : Space n, ∀ {y : ℕ → Space (l + k)} {u : ℕ → ℕ},
      Tracks B.point b (f ∘ y) u → (∀ᶠ t in atTop, y t ∈ D.realDomain) →
      ∃ v : ℕ → Space n, Tendsto v atTop (𝓝 w) ∧ ∀ᶠ t in atTop,
        fderiv ℝ f (y t) (Pi.single (Fin.castAdd k j) 1) = srcIncl n k (v t)) :
    TrackedPartial A i := by
  intro j
  obtain ⟨w, hw⟩ := columns j
  obtain ⟨d, hd⟩ := h.action w
  refine ⟨d, ?_⟩
  intro y s tr inside
  obtain ⟨u, hu⟩ := track tr inside
  obtain ⟨v, limit, col⟩ := hw hu inside
  refine (hd hu (inside.mono fun _ hy => old _ hy) limit).congr' ?_
  filter_upwards [inside, col] with t hy hc
  have same : (fun x => D.realBackgroundFunction x i) =ᶠ[𝓝 (y t)]
      (fun z => C.realBackgroundFunction z i) ∘ f := by
    filter_upwards [D.realDomain_open.mem_nhds hy] with x hx
    exact dependent_background (old x hx) hx dep (scale x hx)
  have bg := differentiableAt_pi.mp
    (C.realBackground_analytic _ (old _ hy)).differentiableAt i
  rw [same.fderiv_eq, (bg.hasFDerivAt.comp _ (diff _ hy).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, hc]
  rfl

theorem restrict {Z : PacketCore T' F n b} {W : PacketRegimeWitness Z}
    (h : TrackedPartial B i) (dep : i ∉ range F.freeNode)
    (old : Z.realDomain ⊆ C.realDomain)
    (scale : ∀ x ∈ Z.realDomain, Z.realScaleFunction x = C.realScaleFunction x)
    (track : ∀ {y : ℕ → Space (n + k)} {s : ℕ → ℕ}, Tracks W.point b y s →
      ∃ u, Tracks B.point b y u) : TrackedPartial W i := by
  refine h.pull dep id (fun _ _ => differentiableAt_id) (fun _ hx => old hx) scale
    (fun tr _ => track tr) ?_
  intro j
  refine ⟨Pi.single j 1, fun _ _ => ⟨fun _ => Pi.single j 1, tendsto_const_nhds, ?_⟩⟩
  exact Eventually.of_forall fun _ => by rw [source_single, fderiv_id]; rfl

#print axioms initial
#print axioms pull
#print axioms restrict

end Hilbert16.CleanRoom.TrackedPartial
