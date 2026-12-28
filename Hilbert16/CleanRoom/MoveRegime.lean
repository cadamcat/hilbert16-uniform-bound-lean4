import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The retained anchor sequence for each ordinary change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

namespace Move

theorem affine_hit (c c' : Space N) (L : Space N ≃L[ℝ] Space N) (x : Space (N + K)) :
    affinePacketInput K c c' L (affinePacketInput K c' c L.symm x) = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · let t : Space N := fun q => x (Fin.castAdd K q)
    rw [affinePacketInput_ordinary]
    have eq : (fun q => affinePacketInput K c' c L.symm x (Fin.castAdd K q)) =
        c' - L.symm c + L.symm t :=
      funext fun q => affinePacketInput_ordinary _ _ _ _ _
    rw [eq, affineOrdinaryMap, map_add, map_sub, L.apply_symm_apply, L.apply_symm_apply]
    change c i - L c' i + (L c' i - c i + t i) = t i
    ring
  · simp

theorem affine_samples (B : PacketRegimeWitness (Y 0).core)
    {c' : Space N} (L : Space N ≃L[ℝ] Space N)
    (ok : ((Move.affine c c' L).calculate Y).isSome) :
    RegimeAt ((Move.affine c c' L).slots Y ok 0).core
      ((Move.affine c c' L).sample K B.point) := by
  refine regime_at_hits _ Y ok B _ (fun a => affine_hit c c' L _) ?_
  have cont := (affineOrdinaryMap_analytic c' c L.symm c).continuousAt
  have lim := cont.tendsto.comp B.ordinary_converges
  rw [affineOrdinaryMap_base] at lim
  simpa only [sample, affinePacketInput_ordinary, Function.comp_def] using lim

theorem section_samples {l : ℕ}
    {Z : Fin (d + 1) → RealPacketField Tag G (l + 1) 0}
    (B : PacketRegimeWitness (Z 0).core)
    (ok : ((Move.section l).calculate Z).isSome) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt ((Move.section l).slots Z ok 0).core
      ((Move.section l).sample K (B.point ∘ s)) := by
  let W := ((Move.section l).slots Z ok 0).core
  let x := remove l K ∘ B.point
  have ord : Tendsto (fun a i => x a (Fin.castAdd K i)) atTop (𝓝 (0 : Space l)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [x, Function.comp_apply, remove, Fin.append_left, Pi.zero_apply] using
      tendsto_pi_nhds.mp B.ordinary_converges i.castSucc
  have free (a : ℕ) (i : Fin K) :
      x a (Fin.natAdd l i) = B.point a (Fin.natAdd (l + 1) i) := by
    simp only [x,Function.comp_apply,remove,Fin.append_right]
  have room : ∀ᶠ a in atTop, x a ∈ W.realDomain := by
    filter_upwards [ord.eventually (W.ordinaryDomain_open.mem_nhds W.ordinary_contains)]
      with a ha
    apply (W.real_domain_product _).mpr
    have domain : W.freeDomain = (Z 0).core.freeDomain :=
      ((((Move.section l).calculate Z).get ok).property.2 0).1
    refine ⟨ha,?_⟩
    simp only [domain, free]
    exact (((Z 0).core.real_domain_product _).mp (B.admissible a)).2
  exact regimeAt_of_free_tail B W x room ord free

theorem selected_regime (B : PacketRegimeWitness (Y 0).core)
    {l : ℕ} {c' : Space l} (t : Move c c') (ok : (t.calculate Y).isSome) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt (t.slots Y ok 0).core (t.sample K (B.point ∘ s)) := by
  cases t with
  | affine _ _ L => exact ⟨id,strictMono_id,affine_samples (Y := Y) B L ok⟩
  | @passive n q b r u hu =>
    refine ⟨id,strictMono_id,regime_at_hits _ Y ok B _ ?_ ?_⟩
    · intro a
      exact passiveInputProjection_insert _ _ _ _ _
    · apply tendsto_pi_nhds.mpr
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [sample,passiveInputInsert,Fin.append_left,Function.comp_apply,id_eq] using
          tendsto_pi_nhds.mp B.ordinary_converges j
      · simpa only [sample,passiveInputInsert,Fin.append_left,Fin.append_right] using
          tendsto_pi_nhds.mp hu j
  | «section» _ => exact section_samples (Z := Y) B ok

end Move

theorem StageHistory.ordinary_of_moves (H : StageHistory source Y B)
    (computed : ∀ {l : ℕ} {c' : Space l} (t : Move c c'), (t.calculate Y).isSome) :
    H.OrdinaryChanges :=
  fun {_ _} t => ⟨computed t,t.selected_regime B (computed t)⟩

#print axioms StageHistory.ordinary_of_moves

end Hilbert16.CleanRoom
