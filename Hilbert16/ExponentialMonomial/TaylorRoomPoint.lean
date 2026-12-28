import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTermJets
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# A Taylor room at a test point

A representative of a lifted function with the lift of an evaluation, whose
domain contains the test input, has the evaluation's jets there. Hence a
Taylor room with the band lift of a base evaluation has, at a test input, the
determination's scales and backgrounds as values, the base background jets
as background jets, and the base background-atlas jets as factor jets.
Source: 04-calculus.tex:95–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Two representatives with one tag have the same jets at a common point. -/
theorem representative_jet_agree {d : ℕ} (g : LiftedFunction Tag d) {r s : g.Representative}
    (htag : g.tag r = g.tag s) {x : ComplexSpace d} (hr : x ∈ g.domain r) (hs : x ∈ g.domain s)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (g.value r) x = complexIndependentJet w (g.value s) x := by
  have hev : g.value r =ᶠ[𝓝 x] g.value s := by
    filter_upwards [((g.domain_open r).inter (g.domain_open s)).mem_nhds ⟨hr, hs⟩] with y hy
    exact g.overlap r s htag hy
  exact (complexIndependentJet_eventuallyEq hev w).self_of_nhds

/-- An evaluation's jet is the jet of any representative with its lift whose
domain contains the input. -/
theorem liftedEvaluation_jet_eq_rep {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (r : g.Representative) (htag : g.tag r = V.lift) (hx : input z ∈ g.domain r)
    (w : List (ComplexDerivativeSlot d)) :
    V.jet w z = complexIndependentJet w (g.value r) (input z) := by
  obtain ⟨W, r', _, hzW, htag', hloc⟩ := V.locally_represented z hz
  obtain ⟨hx', hjet⟩ := hloc z ⟨hzW, hz⟩
  rw [hjet w]
  exact representative_jet_agree g (htag'.trans htag.symm) hx' hx w

namespace TaylorRoom

variable {R' : PacketRequest m n k b} {T : PacketTest F n b R'} {C : PacketCore Tag F n b}
  (E : PacketEvaluation C T) {sign : Bool} {band : Fin m}
  {terms : List (TaylorTerm m band.val)} (Rm : TaylorRoom C sign band terms)

include E in
/-- The logarithm values of the room at a test input are the determination's. -/
theorem logarithm_at (hlift : Rm.room.lift = E.lift sign band) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) (hx : T.input z ∈ Rm.room.domain) (l : Fin m) :
    (C.logarithm sign band l).value (Rm.room.logarithm l) (T.input z) =
      (T.geometry.determination sign band).logarithm l z := by
  have h := liftedEvaluation_jet_eq_rep (E.logarithm sign band l) hz (Rm.room.logarithm l)
    ((Rm.room.logarithm_lift l).trans (hlift.trans (E.logarithm_lift sign band l).symm))
    (((Rm.room.mem_domain _).mp hx).1 l) []
  rw [E.logarithm_identity sign band l z hz] at h
  exact h.symm

include E in
theorem scaleValue_at (hlift : Rm.room.lift = E.lift sign band) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) (hx : T.input z ∈ Rm.room.domain) (l : Fin m) :
    Rm.room.scaleValue l (T.input z) = (T.geometry.determination sign band).scale l z := by
  unfold CurrentRoom.scaleValue BandDetermination.scale
  rw [Rm.logarithm_at E hlift hz hx l]

include E in
/-- The background jets of the room at a test input are the base background jets. -/
theorem background_jet_at (hlift : Rm.room.lift = E.lift sign band) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) (hx : T.input z ∈ Rm.room.domain) (l : Fin m)
    (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w ((C.background sign band l).value (Rm.room.background l)) (T.input z) =
      (E.background sign band l).jet w z :=
  (liftedEvaluation_jet_eq_rep (E.background sign band l) hz (Rm.room.background l)
    ((Rm.room.background_lift l).trans (hlift.trans (E.background_lift sign band l).symm))
    (((Rm.room.mem_domain _).mp hx).2 l) w).symm

include E in
theorem background_at (hlift : Rm.room.lift = E.lift sign band) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) (hx : T.input z ∈ Rm.room.domain) (l : Fin m) :
    (C.background sign band l).value (Rm.room.background l) (T.input z) =
      (T.geometry.determination sign band).background z l := by
  have h := Rm.background_jet_at E hlift hz hx l []
  rw [E.background_identity sign band l z hz] at h
  exact h

include E in
/-- The factor jets of the room at a test input are the base background-atlas jets. -/
theorem factor_jet_at (hlift : Rm.room.lift = E.lift sign band) {z : ℂ}
    (hx : T.input z ∈ Rm.domain) (f : termFactors terms)
    (hzf : z ∈ E.backgroundRawDomain f.1.1 sign ⟨band.castSucc, f.1.2⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (fun y => Rm.factorValue y f) (T.input z) =
      (E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩).jet w z :=
  (liftedEvaluation_jet_eq_rep (E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩) hzf
    (Rm.factor f) ((Rm.factor_lift f).trans
      (hlift.trans (E.backgroundRaw_lift f.1.1 sign band f.1.2).symm))
    (((Rm.mem_domain _).mp hx).2 f) w).symm

end TaylorRoom

end Hilbert16.ExponentialMonomial
