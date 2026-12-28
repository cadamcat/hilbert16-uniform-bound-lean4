import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # Cofinal selections of the computed center and its inherited indices -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {X Z : Endpoint source} {i : Fin (X.d+1)} {j : Fin (Z.d+1)}
  {r L : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}

set_option backward.isDefEq.respectTransparency false in
theorem projected.select (h : projected X i r Z j L s w)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    projected X i r (Z.select t ht) j L (s ∘ t) (w ∘ t) := by
  obtain ⟨dim,hs,clock,pos,multiple,lim,raw⟩ := h
  refine ⟨dim,hs.comp ht,?_,pos,multiple,lim.comp ht.tendsto_atTop,?_⟩
  · intro a
    rw [Z.select_index t ht, Function.comp_apply, Function.comp_apply]
    exact clock (t a)
  obtain ⟨Tag₁,m₁,k₁,n₁,d₁,F₁,b₁,Y₁,A₁,H₁,
    Tag₂,m₂,k₂,n₂,d₂,F₂,b₂,Y₂,A₂,H₂,
    Tag₃,m₃,k₃,n₃,d₃,F₃,b₃,Y₃,A₃,H₃,
    z,j₀,a,b,u,start,step,pick,axis,center,Jdim,Ydim,jsel,jval,stepsW,stepsJ,tail,read⟩ := raw
  let next : Z.Earlier (Z.select t ht) := Z.history.subsequence_earlier t ht
  have stepClock : Z.indexAt (Z.select t ht) next = t := by
    exact (Endpoint.at_last_step (D := Z) (E := Z.select t ht)
      (i := .select) (f := id) (s := t) rfl).choose_spec.2
  have steps : (Z.select t ht).instructions = Z.instructions ++ [.select] :=
    Z.history.subsequence_instructions t ht
  apply H₁.endpoint.reached
  apply H₂.endpoint.reached
  apply H₃.endpoint.reached
  obtain ⟨tail₀,tailEq,only⟩ := tail
  refine ⟨z,j₀,a,b,u,start,step,pick.trans next,axis,center,Jdim,Ydim,jsel,jval,stepsW,stepsJ,
      ⟨tail₀ ++ [.select], ?_, ?_⟩,?_⟩
  · rw [steps,tailEq,List.append_assoc]
  · intro x hx
    rcases List.mem_append.mp hx with earlier | final
    · exact only x earlier
    · exact List.mem_singleton.mp final
  · intro q
    change w (t q) = _
    rw [Endpoint.indexAt_trans pick next, stepClock, Function.comp_apply]
    exact read (t q)

/-- In exact mode, absence of the exact-zero restriction makes the
transverse derivative nonzero eventually on the projected sequence. -/
theorem projected.transverse_nonzero (h : projected X i r Z j L s w)
    (no : ¬ restrictible X i r .zeros) : ∀ᶠ a in atTop, w a ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,raw⟩ := h
  obtain ⟨Tag₁,m₁,k₁,n₁,d₁,F₁,b₁,Y₁,A₁,H₁,
    Tag₂,m₂,k₂,n₂,d₂,F₂,b₂,Y₂,A₂,H₂,
    Tag₃,m₃,k₃,n₃,d₃,F₃,b₃,Y₃,A₃,H₃,
    z,_,_,_,_,start,step,pick,axis,_,_,_,_,_,_,_,_,read⟩ := raw
  have nz : ∀ᶠ q in atTop, derivativeValues H₁.endpoint z r q ≠ 0 := by
    by_contra! h
    exact no ⟨rfl,H₁.endpoint.reached _ ⟨z,axis,h⟩⟩
  have strict := ((Endpoint.ancestor_clock start).1.comp (Endpoint.ancestor_clock step).1).comp
    (Endpoint.ancestor_clock pick).1
  filter_upwards [strict.tendsto_atTop.eventually nz] with a ha
  rw [read a]
  exact ha

#print axioms projected.select
#print axioms projected.transverse_nonzero

end Hilbert16.CleanRoom.InductionCases
