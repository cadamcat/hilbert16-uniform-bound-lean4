import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
/-! # Synchronization after adjustments of new free residuals -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E J : Endpoint source}
  {s : ℕ → ℕ}

/-- The positions in the two histories need not have the same
residual values. The physical free inputs remain equal on the
given common clock, by the constructor of every adjustment.
Source: `04-calculus.tex:1109–1137`, `05-elimination.tex:138–155,387–400`. -/
theorem Retention.matched_of_clock {p : Retention E.first J} (h : p.Primitive s)
    {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (clock : ∀ a, J.index (u a) = E.index (v a)) :
    Retention.Matched (E := E) p s := by
  refine ⟨h,u,v,hu,hv,fun a => ⟨clock a,fun i => ?_⟩⟩
  have eq : J.history.index (u a) = E.history.index (v a) := clock a
  exact (J.history.original_free i (u a)).trans
    ((congrArg (fun q => A.point q (Fin.natAdd n i)) eq).trans
      (E.history.original_free i (v a)).symm)

variable {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Q : RealPacketField Tag G N c} {B : PacketRegimeWitness Q.core}
  (O : Origin source Q B)

/-- A legal adjustment of a new free residual at the first
chart still has a matched retest. In particular it need not fix
the whole current free block. Source: `05-elimination.tex:138–155,
254–269,387–400`. -/
theorem Retention.adjusted_start
    (offset : ℕ → Space (N + K)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (O.oldFree i)) = 0)
    (ok : RegimeAt Q.core (fun a => B.point a + offset a))
    (j : Fin K) (moved : ∃ a, offset a (Fin.natAdd N j) ≠ 0)
    (p : Retention (StageHistory.start O).endpoint J) (initial : p.Primitive s) :
    let E := ((StageHistory.start O).adjust offset small fixed ok).endpoint
    j ∉ range O.oldFree ∧ ¬ E.history.chain.fixedFree ∧
      Retention.Matched (E := E) p s := by
  obtain ⟨a,ha⟩ := moved
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact ha (fixed a i)
  · intro retained
    exact ha (retained.2 a j)
  · have same := initial.2.2.2.1
    obtain ⟨N₀,clock⟩ := eventually_atTop.mp same.2.2.1
    have grow : StrictMono (fun a : ℕ => a + N₀) :=
      fun _ _ h => Nat.add_lt_add_right h _
    exact Retention.matched_of_clock
      (E := ((StageHistory.start O).adjust offset small fixed ok).endpoint)
      initial grow (same.1.comp grow) (fun a => clock _ (Nat.le_add_left _ _))

#print axioms Retention.adjusted_start
#print axioms Retention.incompatible_parity

end Hilbert16.CleanRoom
