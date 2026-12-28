import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.MixedLayers.Pending.PrimaryLeadingLimit
/-! # Passive replay of the original primitive arguments

The projected real room preserves kernel admission and the old triangular
rows. All primitive clocks and bounded arguments are then obtained by
the same retained-coordinate projection.
Source: `04-calculus.tex:1107–1136`, `08-mixed.tex:105–127`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.FlagSequences Hilbert16.MixedLayers
open Refinement

variable {Tag : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b} {K : ScalarKernel a}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

private theorem ordinary_value (t : Space S.ordinaryCount) :
    ordinary S t = fun j => t (S.retainedOrdinary j) :=
  funext (coordinateSelector_apply S.retainedOrdinary t)

private theorem primary_ratio_limit (U V : PrimaryCombination C) :
    let ratio := fun q => U.eval (C.reference q) / V.eval (C.reference q)
    Tendsto ratio atTop (𝓝 0) ∨
      (∃ c : ℝ, 0 < c ∧ Tendsto ratio atTop (𝓝 c)) ∨ Tendsto ratio atTop atTop := by
  obtain ⟨i,hi,bi⟩ := U.positive_leading
  obtain ⟨j,hj,bj⟩ := V.positive_leading
  let scale := fun q l => C.scale (C.reference q) l
  let factor := fun q => (U.eval (C.reference q) / scale q i) /
    (V.eval (C.reference q) / scale q j)
  have scales (q : ℕ) (l : Fin m) : 0 < scale q l := by
    change 0 < C.scale (C.reference q) l
    rw [← C.reference_scale]
    exact C.flag.positive q l
  have limitV := primaryCombination_leading_limit V j hj bj
  have limitFactor : Tendsto factor atTop (𝓝 (U.coefficient i / V.coefficient j)) :=
    (primaryCombination_leading_limit U i hi bi).div limitV hj.ne'
  have ratio : (fun q => U.eval (C.reference q) / V.eval (C.reference q)) =ᶠ[atTop]
      fun q => factor q * (scale q i / scale q j) := by
    filter_upwards [limitV.eventually (Ioi_mem_nhds hj)] with q hq
    have nonzero : V.eval (C.reference q) ≠ 0 :=
      ((div_pos_iff_of_pos_right (scales q j)).mp hq).ne'
    dsimp [factor]
    field_simp [(scales q i).ne', (scales q j).ne', nonzero]
  have small {u v : Fin m} (h : u < v) :
      Tendsto (fun q => scale q v / scale q u) atTop (𝓝 0) := by
    simpa only [scale, ← C.reference_scale] using C.flag.hierarchy u v h
  rcases lt_trichotomy j i with before | rfl | after
  · exact Or.inl (by simpa only [mul_zero] using (limitFactor.mul (small before)).congr' ratio.symm)
  · refine Or.inr (Or.inl ⟨_,div_pos hi hj,?_⟩)
    apply limitFactor.congr'
    filter_upwards [ratio] with q h
    simpa only [div_self (scales q j).ne',mul_one] using h.symm
  · refine Or.inr (Or.inr ?_)
    have positive : ∀ᶠ q in atTop, 0 < scale q j / scale q i :=
      Eventually.of_forall fun q => div_pos (scales q j) (scales q i)
    have large : Tendsto (fun q => scale q i / scale q j) atTop atTop := by
      simpa only [Function.comp_def, inv_div] using
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨small after,positive⟩)
    exact (limitFactor.pos_mul_atTop (div_pos hi hj) large).congr' ratio.symm

private theorem extended_coefficient_mem {c : Space m} {i : Fin S.scaleCount}
    (h : extendScaleCoefficient S.oldNode c i ≠ 0) : i ∈ range S.oldNode := by
  by_contra absent
  exact h (extendScaleCoefficient_new _ _ _ absent)

private def replayOrdinary (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    (u : BoundedOrdinaryInput C.ordinaryDomain) : BoundedOrdinaryInput D.ordinaryDomain :=
  ⟨u.value ∘ ordinary S, fun t ht => (u.analytic _ (ord ht)).comp ((ordinary S).analyticAt t),
    u.bound, u.bound_positive, fun _ ht => u.bounded _ (ord ht)⟩

private def replayPrimary (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    (u : PrimaryCombination C) : PrimaryCombination D where
  coefficient := extendScaleCoefficient S.oldNode u.coefficient
  ordinary := replayOrdinary ord u.ordinary
  positive_leading := by
    obtain ⟨j,hj,before⟩ := u.positive_leading
    exact ⟨S.oldNode j, by simpa using hj,extendScaleCoefficient_before _ _ _ before⟩
  primary_logs := by
    intro i hi
    obtain ⟨j,rfl⟩ := extended_coefficient_mem hi
    exact S.old_dependent j (u.primary_logs j (by simpa using hi))
  polynomial_logs := by
    intro i hi l hl
    obtain ⟨j,rfl⟩ := extended_coefficient_mem hi
    have hj : u.coefficient j ≠ 0 := by simpa using hi
    have nj := u.primary_logs j hj
    have mem : l ∈ range S.oldNode := by
      by_contra absent
      exact hl (S.no_new_old_terms j nj l absent)
    obtain ⟨p,rfl⟩ := mem
    exact S.old_dependent p (u.polynomial_logs j hj p (by simpa only [S.old_coefficient j nj] using hl))

private theorem replayPrimary_leads (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    (u : PrimaryCombination C) {i : Fin S.scaleCount}
    (h : (replayPrimary ord u).LeadsAt i) : ∃ j, S.oldNode j = i ∧ u.LeadsAt j := by
  obtain ⟨j,rfl⟩ := extended_coefficient_mem h.1.ne'
  refine ⟨j,rfl,?_,fun l hl => ?_⟩
  · simpa only [replayPrimary, extendScaleCoefficient_old] using h.1
  · simpa only [replayPrimary, extendScaleCoefficient_old] using h.2 (S.oldNode l) (S.oldNode.strictMono hl)

private def replayClock {r : ℕ} {u : Fin r → PrimaryCombination C}
    (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    (clock : ClockExpression C r u) :
    ClockExpression D r (fun i => replayPrimary ord (u i)) :=
  match clock with
  | .primary i => .primary i
  | .ordinary v => .ordinary (replayOrdinary ord v)

private theorem replayClock_primary {r : ℕ} {u : Fin r → PrimaryCombination C}
    (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    (clock : ClockExpression C r u) : (replayClock ord clock).IsPrimary ↔ clock.IsPrimary := by
  cases clock <;> rfl

private theorem replayClock_eq_primary {r : ℕ} {u : Fin r → PrimaryCombination C}
    (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    {clock : ClockExpression C r u} {i : Fin r}
    (h : replayClock ord clock = .primary i) : clock = .primary i := by
  cases clock with
  | primary j =>
    have eq : (ClockExpression.primary j : ClockExpression D r _) = .primary i := h
    cases eq
    rfl
  | ordinary v => cases h

private theorem replayRows {r : ℕ} {u : Fin r → PrimaryCombination C}
    (ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain)
    {clock : Fin 2 → ClockExpression C r u} {aux : Fin r}
    (rows : MixedAuxiliaryRows clock aux) :
    MixedAuxiliaryRows (fun j => replayClock ord (clock j)) aux := by
  intro p₀ p₁ l₀ l₁ i h₀ h₁ lead₀ lead₁ leadAux
  obtain ⟨a₀,rfl,ha₀⟩ := replayPrimary_leads ord _ lead₀
  obtain ⟨a₁,rfl,ha₁⟩ := replayPrimary_leads ord _ lead₁
  obtain ⟨c,rfl,hc⟩ := replayPrimary_leads ord _ leadAux
  have old := rows p₀ p₁ a₀ a₁ c (replayClock_eq_primary ord h₀) (replayClock_eq_primary ord h₁)
    ha₀ ha₁ hc
  have row {u : PrimaryCombination C} {j : Fin m} (hl : u.LeadsAt j) :
      S.signature.coefficient (S.oldNode j) =
        extendScaleCoefficient S.oldNode (F.coefficient j) := by
    have dep := u.primary_logs j hl.1.ne'
    funext l
    by_cases keep : l ∈ range S.oldNode
    · obtain ⟨p,rfl⟩ := keep
      rw [extendScaleCoefficient_old,S.old_coefficient j dep]
    · rw [extendScaleCoefficient_new _ _ _ keep,S.no_new_old_terms j dep l keep]
  have addRows (x y z : Space m) (h : x = y + z) :
      extendScaleCoefficient S.oldNode x =
        extendScaleCoefficient S.oldNode y + extendScaleCoefficient S.oldNode z := by
    funext l
    by_cases keep : l ∈ range S.oldNode
    · obtain ⟨j,rfl⟩ := keep
      exact (by simpa only [Pi.add_apply, extendScaleCoefficient_old] using congrFun h j)
    · simp only [Pi.add_apply, extendScaleCoefficient_new _ _ _ keep, zero_add]
  constructor
  · intro order
    obtain ⟨after,eq⟩ := old.1 (S.oldNode.lt_iff_lt.mp order)
    refine ⟨S.oldNode.strictMono after,?_⟩
    rw [row ha₀,row ha₁,row hc]
    exact addRows _ _ _ eq
  · intro order
    obtain ⟨after,eq⟩ := old.2 (S.oldNode.lt_iff_lt.mp order)
    refine ⟨S.oldNode.strictMono after,?_⟩
    rw [row ha₀,row ha₁,row hc]
    exact addRows _ _ _ eq

/-- On a retained-coordinate chart that projects inside the original
chart, replay the given primitive map with the same argument function
composed with the projection.
Source: `04-calculus.tex:1107–1136`, `08-mixed.tex:105–127`. -/
theorem replay_primitive_map {model : PrimitiveCertificate K}
    (input : PrimitiveFlagMap model C)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q)) :
    ∃ replay : PrimitiveFlagMap model D,
      replay.arguments = input.arguments ∘ project S free ∧ PrimitiveRooms.passive replay free := by
  have ord : MapsTo (ordinary S) D.ordinaryDomain C.ordinaryDomain := by
    intro t ht
    let s := packetFreeInput (D.reference 0)
    have hs : s ∈ D.freeDomain := D.reference_free 0
    have inside : Fin.append t s ∈ D.domain := by
      simpa only [RealFlagCoordinates.domain,mem_ofPred_eq,Fin.append_left,Fin.append_right] using
        (show t ∈ D.ordinaryDomain ∧ s ∈ D.freeDomain from ⟨ht,hs⟩)
    simpa only [project, packetOrdinaryInput, Fin.append_left, ordinary_value] using
      (maps inside).1
  let π := coordinatePullback S.retainedOrdinary free
  let prim := fun j => replayPrimary ord (input.primary j)
  let clock := fun j => replayClock ord (input.clockExpression j)
  have evalPrimary (u : PrimaryCombination C) x (hx : x ∈ D.domain) :
      (replayPrimary ord u).eval x = u.eval (project S free x) := by
    simp only [PrimaryCombination.eval, replayPrimary, replayOrdinary, extendScaleCoefficient_sum,
      Function.comp_apply, project, Fin.append_left]
    exact congrArg (· + u.ordinary.value (ordinary S (packetOrdinaryInput x)))
      (Finset.sum_congr rfl fun l _ => congrArg (u.coefficient l * ·) (scales x hx l))
  have evalClock {r : ℕ} {u : Fin r → PrimaryCombination C}
      (e : ClockExpression C r u) (x : Space (S.ordinaryCount + S.freeCount)) (hx : x ∈ D.domain) :
      (replayClock ord e).eval x = e.eval (project S free x) := by
    cases e with
    | primary j => exact evalPrimary (u j) x hx
    | ordinary v =>
      simp only [replayClock,ClockExpression.eval,replayOrdinary,Function.comp_apply,
        ordinary_value,project,Fin.append_left]
  let projected (j : Fin 2) := model.clock j ∘ input.arguments ∘ project S free ∘ D.reference
  let original (j : Fin 2) := model.clock j ∘ input.arguments ∘ C.reference
  have clockRef (j : Fin 2) : projected j = original j ∘ sub := by
    funext q
    simp only [projected,original,Function.comp_apply,references]
  have isPrimary j := replayClock_primary ord (input.clockExpression j)
  let Y : PrimitiveFlagMap model D :=
    { primaryCount := input.primaryCount
      primary := prim
      arguments := input.arguments ∘ project S free
      arguments_analytic := fun x hx => (input.arguments_analytic _ (maps hx)).comp (π.analyticAt x)
      admitted := fun _ hx => input.admitted _ (maps hx)
      clockExpression := clock
      clock_identity := fun x hx j =>
        (input.clock_identity _ (maps hx) j).trans (evalClock (input.clockExpression j) x hx).symm
      boundedArguments := input.boundedArguments ∘ ordinary S
      bounded_analytic := fun t ht => (input.bounded_analytic _ (ord ht)).comp ((ordinary S).analyticAt t)
      bounded_identity := fun x hx => by
        simpa only [Function.comp_apply,ordinary_value,project,Fin.append_left] using
          input.bounded_identity _ (maps hx)
      large_clock_regime := by
        cases model with
        | additiveA spec cert | additiveB spec cert =>
          obtain ⟨fast,ratio,inner⟩ := input.large_clock_regime
          refine ⟨(isPrimary 1).2 fast, ?_, ?_⟩
          · change Tendsto (fun q => projected 1 q / projected 0 q) atTop atTop
            rw [clockRef 1,clockRef 0]
            exact ratio.comp strict.tendsto_atTop
          · change (Tendsto (projected 0) atTop atTop ∧ (clock 0).IsPrimary) ∨
              ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto (projected 0) atTop (𝓝 q₀)
            rw [clockRef 0]
            rcases inner with ⟨large,primary⟩ | ⟨q₀,one,limit⟩
            · exact Or.inl ⟨large.comp strict.tendsto_atTop,(isPrimary 0).2 primary⟩
            · exact Or.inr ⟨q₀,one,limit.comp strict.tendsto_atTop⟩
        | layer spec cert | stable spec cert =>
          obtain ⟨old,large⟩ := input.large_clock_regime
          refine ⟨(isPrimary 0).2 old,?_⟩
          change Tendsto (projected 0) atTop atTop
          rw [clockRef 0]
          exact large.comp strict.tendsto_atTop
        | mixed spec cert =>
          obtain ⟨old₀,old₁,large₀,large₁,slope,aux⟩ := input.large_clock_regime
          refine ⟨(isPrimary 0).2 old₀,(isPrimary 1).2 old₁,?_,?_,?_,?_⟩
          · change Tendsto (projected 0) atTop atTop
            rw [clockRef 0]
            exact large₀.comp strict.tendsto_atTop
          · change Tendsto (projected 1) atTop atTop
            rw [clockRef 1]
            exact large₁.comp strict.tendsto_atTop
          · intro damped
            change Tendsto (fun q => projected 1 q / projected 0 q) atTop (𝓝 spec.slopeLimit)
            rw [clockRef 1,clockRef 0]
            exact (slope damped).comp strict.tendsto_atTop
          · intro edge
            let ratio := fun q => original 1 q / original 0 q
            have refDomain (q : ℕ) : C.reference q ∈ C.domain :=
              ⟨C.reference_ordinary q,C.reference_free q⟩
            obtain ⟨j₀,h₀⟩ : ∃ j, input.clockExpression 0 = .primary j := by
              cases h : input.clockExpression 0 with
              | primary j => exact ⟨j,rfl⟩
              | ordinary v => simp only [h,ClockExpression.IsPrimary] at old₀
            obtain ⟨j₁,h₁⟩ : ∃ j, input.clockExpression 1 = .primary j := by
              cases h : input.clockExpression 1 with
              | primary j => exact ⟨j,rfl⟩
              | ordinary v => simp only [h,ClockExpression.IsPrimary] at old₁
            have ratio_eq : ratio =
                fun q => (input.primary j₁).eval (C.reference q) / (input.primary j₀).eval (C.reference q) := by
              funext q
              have v₀ := input.clock_identity _ (refDomain q) 0
              have v₁ := input.clock_identity _ (refDomain q) 1
              rw [h₀] at v₀
              rw [h₁] at v₁
              simpa only [ratio,original,Function.comp_apply,ClockExpression.eval] using
                congrArg₂ (· / ·) v₁ v₀
            have possibilities : Tendsto ratio atTop (𝓝 0) ∨
                (∃ c : ℝ, 0 < c ∧ Tendsto ratio atTop (𝓝 c)) ∨ Tendsto ratio atTop atTop := by
              rw [ratio_eq]
              exact primary_ratio_limit _ _
            have oldEdge : Tendsto ratio atTop (𝓝 0) ∨ Tendsto ratio atTop atTop := by
              rcases possibilities with zero | ⟨c,pos,finite⟩ | large
              · exact Or.inl zero
              · exfalso
                change Tendsto (fun q => projected 1 q / projected 0 q) atTop (𝓝 0) ∨
                  Tendsto (fun q => projected 1 q / projected 0 q) atTop atTop at edge
                rw [clockRef 1,clockRef 0] at edge
                have hfin := finite.comp strict.tendsto_atTop
                rcases edge with zero | large
                · exact pos.ne' (tendsto_nhds_unique hfin zero)
                · have upper := hfin.eventually (Iio_mem_nhds (show c < c + 1 by linarith))
                  obtain ⟨q,hq⟩ := (upper.and (large.eventually_ge_atTop (c + 1))).exists
                  exact not_lt_of_ge hq.2 hq.1
              · exact Or.inr large
            obtain ⟨r,auxiliary⟩ := aux oldEdge
            refine ⟨r,auxiliary.imp (fun tied q => ?_) (replayRows ord)⟩
            rw [evalPrimary (input.primary r) _ ⟨D.reference_ordinary q,D.reference_free q⟩,references q]
            simpa only [Function.comp_apply,references] using tied (sub q) }
  refine ⟨Y,rfl,PrimitiveRooms.passive_of_projection Y free
    (fun t s => input.arguments (Fin.append (ordinary S t) s)) ?_⟩
  intro t _ s _
  change input.arguments (coordinatePullback S.retainedOrdinary free (Fin.append t s)) = _
  simp only [coordinatePullback_append,ordinary_value,Function.comp_def]

#print axioms replay_primitive_map

end Hilbert16.CleanRoom
