import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSlope
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # Directional derivatives after exposing the transverse coordinate -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledTransverseInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open ContinuousLinearMap

variable {w : Fin (E.d+1)} {extra : ℕ} (X : ScheduledTransverseInput E D w extra)

private theorem projected_derivative {N M : ℕ} (p : Space M → Space N) (i : Fin N) (j : Fin M)
    {x : Space M} (smooth : DifferentiableAt ℝ p x)
    (read : ∀ᶠ y in 𝓝 x, p y i = y j) (v : Space M) : fderiv ℝ p x v i = v j := by
  let L : Space N →L[ℝ] ℝ := .proj i
  let J : Space M →L[ℝ] ℝ := .proj j
  have eq : L ∘ p =ᶠ[𝓝 x] J := read
  have diff := (L.hasFDerivAt.comp x smooth.hasFDerivAt).fderiv.symm.trans
    (eq.fderiv_eq.trans J.hasFDerivAt.fderiv)
  exact congrArg (fun A : Space M →L[ℝ] ℝ => A v) diff

theorem differential (uncut : E.NoCut) :
    ∀ᶠ x in D.sourceFilter, ∀ v,
      let u := fderiv ℝ X.input x v
      fderiv ℝ (E.slots w).value (X.input x) u = v (Fin.castAdd D.k X.axis) ∧
      (∀ (i : Fin E.n) (j : Fin D.n), i.val + 1 < E.n → j.val = extra + i.val →
        u (Fin.castAdd E.k i) = v (Fin.castAdd D.k j)) ∧
      ∀ i, u (Fin.natAdd E.n i) = v (Fin.natAdd D.n (X.free i)) := by
  have old := (X.maps.tendsto_source X.strict).eventually uncut.source_inside
  filter_upwards [X.smooth, X.uncut.source_inside, old, X.reads] with x smooth hx on reads v
  have nearby : ∀ᶠ y in 𝓝 x, y ∈ D.field.core.realDomain := D.field.core.realDomain_open.mem_nhds hx
  refine ⟨?_, fun i j lt eq => projected_derivative X.input _ _ smooth.differentiableAt
    (nearby.mono fun y hy => X.ordinary y hy i j lt eq) v,
    fun i => projected_derivative X.input _ _ smooth.differentiableAt
      (nearby.mono fun y hy => X.free_input y hy i) v⟩
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k X.axis)
  have read : (E.slots w).value ∘ X.input =ᶠ[𝓝 x] L := by
    filter_upwards [nearby, reads] with y hy h
    exact (h.1 w).symm.trans (X.coordinate y hy)
  have f := (E.slots w).analytic (X.input x) ((E.chain.rawReady.2.2.2 w).symm.subset on)
  have eq := (f.differentiableAt.hasFDerivAt.comp x smooth.differentiableAt.hasFDerivAt).fderiv.symm.trans
    (read.fderiv_eq.trans L.hasFDerivAt.fderiv)
  exact congrArg (fun A : Space (D.n+D.k) →L[ℝ] ℝ => A v) eq

private theorem fixed_last {n k : ℕ} (L : Space (n+k) →L[ℝ] ℝ) (i : Fin n) (last : i.val + 1 = n)
    (nonzero : L (Pi.single (Fin.castAdd k i) 1) ≠ 0)
    (u v : Space (n+k)) (image : L u = L v)
    (ordinary : ∀ j : Fin n, j.val + 1 < n → u (Fin.castAdd k j) = v (Fin.castAdd k j))
    (free : ∀ j : Fin k, u (Fin.natAdd n j) = v (Fin.natAdd n j)) : u = v := by
  let a := Fin.castAdd k i
  have eq : u-v = (u a-v a) • Pi.single a (1 : ℝ) := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = a
    · simp [h]
    rw [Pi.single_eq_of_ne h, mul_zero, sub_eq_zero]
    induction j using Fin.addCases with
    | left j =>
      have ne : j ≠ i := fun same => h (congrArg (Fin.castAdd k) same)
      have := Fin.val_ne_of_ne ne
      exact ordinary _ (by omega)
    | right j => exact free _
  have gap := congrArg L eq
  rw [map_sub, image, sub_self, map_smul, smul_eq_mul] at gap
  have zero := (mul_eq_zero.mp gap.symm).resolve_right nonzero
  rw [zero, zero_smul] at eq
  exact sub_eq_zero.mp eq

/-- A direction keeping the transverse value fixed is uniquely
determined by the other ordinary and free entries. This identifies
the derivative in a new parameter at fixed transverse coordinate.
Source: `05-elimination.tex:333–378`. -/
theorem fixed_direction (uncut : E.NoCut) (regular : ScheduledTransverse E w) :
    ∀ᶠ x in D.sourceFilter, ∀ v d,
      fderiv ℝ (E.slots w).value (X.input x) d = v (Fin.castAdd D.k X.axis) →
      (∀ (i : Fin E.n) (j : Fin D.n), i.val + 1 < E.n → j.val = extra + i.val →
        d (Fin.castAdd E.k i) = v (Fin.castAdd D.k j)) →
      (∀ i, d (Fin.natAdd E.n i) = v (Fin.natAdd D.n (X.free i))) →
      fderiv ℝ X.input x v = d := by
  obtain ⟨i, c, last, nz, limit⟩ := regular.partial_limit uncut
  have active := (X.maps.tendsto_source X.strict).eventually (limit.eventually (eventually_ne_nhds nz))
  filter_upwards [active, X.differential uncut] with x atX diff v d same ordinary free
  refine fixed_last (fderiv ℝ (E.slots w).value (X.input x)) i last atX _ d
    ((diff v).1.trans same.symm) ?_ (fun j => ((diff v).2.2 j).trans (free j).symm)
  intro j hj
  let l : Fin D.n := ⟨extra + j.val, by rw [X.size]; omega⟩
  exact ((diff v).2.1 j l hj rfl).trans (ordinary j l hj rfl).symm

#print axioms differential
#print axioms fixed_direction

end Hilbert16.CleanRoom.Route.ScheduledTransverseInput
