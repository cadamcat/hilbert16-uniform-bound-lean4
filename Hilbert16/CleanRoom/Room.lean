import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Realization
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Restricting all operands with the original determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

def productSet (U : Set (Space n)) (W : Set (Space k)) : Set (Space (n + k)) :=
  {x | (fun j => x (Fin.castAdd k j)) ∈ U ∧ (fun j => x (Fin.natAdd n j)) ∈ W}

def Inside (K : PacketCore Tag F n b) (U : Set (Space n)) (W : Set (Space k)) : Prop :=
  IsOpen U ∧ b ∈ U ∧ IsOpen W ∧ productSet U W ⊆ K.realDomain

variable (K : PacketCore Tag F n b) (U : Set (Space n)) (W : Set (Space k))

theorem productSet_open (hu : IsOpen U) (hw : IsOpen W) : IsOpen (productSet U W) := by
  have t : Continuous fun x : Space (n + k) => fun j => x (Fin.castAdd k j) :=
    continuous_pi fun _ => continuous_apply _
  have s : Continuous fun x : Space (n + k) => fun j => x (Fin.natAdd n j) :=
    continuous_pi fun _ => continuous_apply _
  exact (hu.preimage t).inter (hw.preimage s)

/-- Restrict only the admissible real points. The ambient function
giving the lift is retained everywhere.
Source: `04-calculus.tex:95–109,223–241,623–652`. -/
def recut (h : Inside K U W) : PacketCore Tag F n b :=
  let sub := h.2.2.2
  let op := productSet_open U W h.1 h.2.2.1
  { K with
    realDomain := productSet U W
    realDomain_open := op
    ordinaryDomain := U
    ordinaryDomain_open := h.1
    ordinary_contains := h.2.1
    freeDomain := W
    freeDomain_open := h.2.2.1
    real_domain_product := fun _ => Iff.rfl
    realLift_locally_fixed := by
      intro x hx
      obtain ⟨O, ho, hxO, fixed⟩ := K.realLift_locally_fixed x (sub hx)
      exact ⟨O ∩ productSet U W, ho.inter op, ⟨hxO, hx⟩,
        fun _ hy => ⟨hy.2, (fixed _ hy.1).2⟩⟩
    realCentral := fun x hx => K.realCentral x (sub hx)
    realRawRoot := fun sign x hx => K.realRawRoot sign x (sub hx)
    realFunction_analytic := fun x hx => K.realFunction_analytic x (sub hx)
    realFunction_identity := fun x hx => K.realFunction_identity x (sub hx)
    realLogarithm := fun x hx => K.realLogarithm x (sub hx)
    realBackground := fun x hx => K.realBackground x (sub hx)
    realScale_analytic := fun x hx => K.realScale_analytic x (sub hx)
    realScale_identity := fun x hx => K.realScale_identity x (sub hx)
    realBackground_analytic := fun x hx => K.realBackground_analytic x (sub hx)
    realBackground_identity := fun x hx => K.realBackground_identity x (sub hx)
    real_logarithm_values := fun x hx => K.real_logarithm_values x (sub hx)
    real_background_values := fun x hx => K.real_background_values x (sub hx)
    real_background_bounded := by
      obtain ⟨M, pos, bound⟩ := K.real_background_bounded
      exact ⟨M, pos, fun x hx => bound x (sub hx)⟩ }

def recutField (P : RealPacketField Tag F n b) (h : Inside P.core U W)
    (law : ComplexDatumLaw (recut P.core U W h)) : RealPacketField Tag F n b where
  core := recut P.core U W h
  data := law.choose
  path_supply := law.choose.pathSupply
  value := P.value
  analytic := fun x hx => P.analytic x (h.2.2.2 hx)
  actual := fun x hx => P.actual x (h.2.2.2 hx)

theorem recutField_lift (P : RealPacketField Tag F n b) (h : Inside P.core U W)
    (law : ComplexDatumLaw (recut P.core U W h)) :
    (recutField U W P h law).core.realLift = P.core.realLift := rfl

theorem recutField_restriction (P : RealPacketField Tag F n b) (h : Inside P.core U W)
    (law : ComplexDatumLaw (recut P.core U W h)) :
    ProductRestriction P (recutField U W P h law) U W := by
  refine ⟨rfl, rfl, h.2.2.2, rfl, rfl, rfl, fun _ _ => rfl, ?_, rfl, fun _ _ => rfl⟩
  intro x hx
  funext i
  unfold RealPacketField.scale
  rw [dite_eq_left hx, dite_eq_left (h.2.2.2 hx)]
  rfl

/-- All members of a simultaneous list use the same lift function,
including its values outside the common room.
Source: `04-calculus.tex:95–109,223–241`. -/
def Compatible (C : PacketCore Tag F n b) (Y : Fin s → PacketCore Tag F n b) : Prop :=
  ∀ i, PacketRestriction C (Y i)

/-- Form the tuple from the datum of each calculated core, using
the same restriction for every operand. Source: `04-calculus.tex:223–241`. -/
def tuple (Y : Fin s → PacketCore Tag F n b) (compatible : Compatible K Y)
    (inside : ∀ i, Inside (Y i) U W) (hc : Inside K U W)
    (law : ∀ i, ComplexDatumLaw (recut (Y i) U W (inside i))) :
    PacketTuple (recut K U W hc) s where
  core i := recut (Y i) U W (inside i)
  data i := (law i).choose
  path_supply i := (law i).choose.pathSupply
  backgroundAtlas i := (compatible i).backgroundAtlas
  background i := (compatible i).background
  logarithm i := (compatible i).logarithm
  lift i := (compatible i).lift
  free_domain _ := rfl

theorem recut_self (K : PacketCore Tag F n b) (h : Inside K K.ordinaryDomain K.freeDomain) :
    recut K K.ordinaryDomain K.freeDomain h = K := by
  have eq : K.realDomain = productSet K.ordinaryDomain K.freeDomain := Set.ext K.real_domain_product
  revert h
  cases K
  simp only at eq
  subst eq
  intro h
  rfl
theorem recut_congr {K K' : PacketCore Tag F n b} (e : K = K') {U : Set (Space n)} {W : Set (Space k)} (h : Inside K U W) :
    recut K U W h = recut K' U W (e ▸ h) := by
  subst e
  rfl
#print axioms recutField_lift
#print axioms recutField_restriction
#print axioms tuple

end Hilbert16.CleanRoom
