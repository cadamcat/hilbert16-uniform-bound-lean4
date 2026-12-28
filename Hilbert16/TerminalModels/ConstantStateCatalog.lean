import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalConstantStateStatement
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateAtlas
import Hilbert16.TerminalModels.ConstantStateCoordinateStatement
import Hilbert16.TerminalModels.ConstantStateEndpoints
import Hilbert16.TerminalModels.EndpointFlows
/-! # Constant-state passage catalogs from finite analytic state coordinates -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

theorem stateAtlasLetter_subarc {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (C : FiniteStateCoordinateAtlas P) (S : StateAtlasLiteralSystems C) (i j : Fin C.count)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (subarc : ScalarSubarc P V curve start finish)
    (hleft : Fin.append (C.parameter V) (planeCoordinates (curve start)) ∈ C.domain i)
    (hright : Fin.append (C.parameter V) (planeCoordinates (curve finish)) ∈ C.domain j) :
    Nonempty (TerminalSubarc (stateAtlasLetter C S i j) V curve start finish) := by
  obtain ⟨G, hduration, hfollows, room, hopen, he, hflow, factor, hfactor, hnonzero, hidentity⟩ :=
    constant_scalar_endpoint_identity P hzero V curve start finish subarc
  let e := endpointPair (curve start) (curve finish)
  let R : Set Plane := {z | Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region}
  have hR : IsOpen R := P.region_fiber_open (A.parameter V)
  have hleftR : leftEndpoint e ∈ R := by
    simpa [e, R, leftEndpoint, endpointPair] using
      subarc.admissible start ⟨le_rfl, subarc.ordered.le⟩
  have hrightR : rightEndpoint e ∈ R := by
    simpa [e, R, rightEndpoint, endpointPair] using
      subarc.admissible finish ⟨subarc.ordered.le, le_rfl⟩
  have hbase : Fin.append (C.parameter V) e ∈ stateAtlasPairDomain C i j := by
    constructor
    · simpa [e, stateAtlasLeftInput_append, leftEndpoint, endpointPair] using hleft
    · simpa [e, stateAtlasRightInput_append, rightEndpoint, endpointPair] using hright
  have happend : Continuous (fun x : Space 4 => Fin.append (C.parameter V) x) :=
    (Fin.continuous_append C.parameterCount 4).comp (continuous_const.prodMk continuous_id)
  have hleftnear : ∀ᶠ x in 𝓝 e, leftEndpoint x ∈ R :=
    (leftEndpoint_analytic e).continuousAt (hR.mem_nhds hleftR)
  have hrightnear : ∀ᶠ x in 𝓝 e, rightEndpoint x ∈ R :=
    (rightEndpoint_analytic e).continuousAt (hR.mem_nhds hrightR)
  have hbasenear : ∀ᶠ x in 𝓝 e, Fin.append (C.parameter V) x ∈ stateAtlasPairDomain C i j :=
    happend.continuousAt ((stateAtlasPairDomain_open C i j).mem_nhds hbase)
  have hnear : ∀ᶠ x in 𝓝 e,
      x ∈ room ∧ leftEndpoint x ∈ R ∧ rightEndpoint x ∈ R ∧
        Fin.append (C.parameter V) x ∈ stateAtlasPairDomain C i j := by
    filter_upwards [hopen.mem_nhds he, hleftnear, hrightnear, hbasenear] with x hx hl hr hb
    exact ⟨hx, hl, hr, hb⟩
  obtain ⟨W, hW, hWopen, hWe⟩ := eventually_nhds_iff.mp hnear
  refine ⟨{
    flow := G
    duration := hduration
    follows := hfollows
    tied := {
      room := W
      room_open := hWopen
      contains := hWe
      flow_room := fun x hx => hflow (hW x hx).1
      argument_room := fun x hx => (hW x hx).2.2.2
      factor := factor
      factor_analytic := hfactor.mono (fun x hx => (hW x hx).1)
      factor_nonzero := fun x hx => hnonzero x (hW x hx).1
      identity := ?_ } }⟩
  intro x hx
  have hD := (hW x hx).2.2.2
  change stateAtlasLeftInput _ (Fin.append (C.parameter V) x) ∈ C.domain i ∧
    stateAtlasRightInput _ (Fin.append (C.parameter V) x) ∈ C.domain j at hD
  simp only [stateAtlasLeftInput_append, stateAtlasRightInput_append] at hD
  change stateAtlasMismatch C i j (Fin.append (C.parameter V) x) = factor x * G.mismatch x
  rw [stateAtlasMismatch, stateAtlasRightInput_append, stateAtlasLeftInput_append,
    C.identity V subarc.degree j (rightEndpoint x) (hW x hx).2.2.1 hD.2,
    C.identity V subarc.degree i (leftEndpoint x) (hW x hx).2.1 hD.1]
  exact hidentity x (hW x hx).1

/-- Finite endpoint coordinate charts with their literal systems give a
finite actual zero-displacement catalog. Its parameter block is fixed by the field alone.
No common chart along the intervening trajectory is assumed.
Source: 09-subdivision.tex:749–757; 10-terminal.tex:9–49,138–140. -/
theorem terminal_constant_state_of_coordinate_atlas {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (C : FiniteStateCoordinateAtlas P) (S : StateAtlasLiteralSystems C) :
    Nonempty (TerminalPieceCatalog P) := by
  let I := Fin C.count × Fin C.count
  let E := Fintype.equivFin I
  refine ⟨{
    count := Fintype.card I
    letter := fun k => stateAtlasLetter C S (E.symm k).1 (E.symm k).2
    complete := ?_ }⟩
  intro V curve start finish subarc
  obtain ⟨i, hi⟩ := C.covered V subarc.degree (curve start)
    (subarc.admissible start ⟨le_rfl, subarc.ordered.le⟩)
  obtain ⟨j, hj⟩ := C.covered V subarc.degree (curve finish)
    (subarc.admissible finish ⟨subarc.ordered.le, le_rfl⟩)
  refine ⟨E (i, j), ?_⟩
  rw [Equiv.symm_apply_apply]
  exact stateAtlasLetter_subarc P hzero C S i j V curve start finish subarc hi hj

/-- A joint analytic state representation and a literal system on its full
endpoint-pair domain give a finite actual constant-state catalog. -/
theorem terminal_constant_state_of_joint_analytic {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (D : Set (Space (a + 2))) (hD : IsOpen D)
    (hf : AnalyticOnNhd ℝ (fun x => (P.coordinate x).2) D)
    (hregion : P.region ⊆ D)
    (S : StateAtlasLiteralSystems (jointStateCoordinateAtlas P D hD hf hregion)) :
    Nonempty (TerminalPieceCatalog P) :=
  terminal_constant_state_of_coordinate_atlas P hzero (jointStateCoordinateAtlas P D hD hf hregion) S

/-- Finite literal coordinate production supplies the complete constant-state
package, including actual flow witnesses and nearby endpoint identities. -/
theorem terminal_constant_state_of_literal_atlas_claim (h : constantStateLiteralAtlasClaim) :
    delta% @_root_.Hilbert16.Blueprint.Packages.terminal_constant_state_wiredStatement := by
  intro d a A P hzero _hatlas
  obtain ⟨C, ⟨S⟩⟩ := h d a A P hzero
  exact terminal_constant_state_of_coordinate_atlas P hzero C S

#print axioms terminal_constant_state_of_coordinate_atlas
#print axioms terminal_constant_state_of_joint_analytic
#print axioms terminal_constant_state_of_literal_atlas_claim

end Hilbert16.TerminalModels

namespace Hilbert16.Blueprint.Packages

open Hilbert16.TerminalModels

/-- Constant transformed states have an ordinary zero-displacement transfer.
Their physical clock and endpoint coordinate remain regular.
Source: 09-subdivision.tex:749–757; 10-terminal.tex:9–49. -/
theorem terminal_constant_state_proof {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (hatlas : P.HasLiteralStateAtlas) :
    Nonempty (TerminalPieceCatalog P) := by
  rcases hatlas with ⟨C, ⟨S⟩⟩
  exact terminal_constant_state_of_coordinate_atlas P hzero C S

#print axioms terminal_constant_state_proof

end Hilbert16.Blueprint.Packages
