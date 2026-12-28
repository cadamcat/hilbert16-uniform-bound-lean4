import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.FormulaEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildFormulaEvaluation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildScalarValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierRawComparison
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedTestFields
/-!
# The isolation formula on a selected test

The actual lifted raw values agree on the common collar. Thus the finite
isolation formula on a selected history reads exactly the scalar expression
of the common controlled family.
Source: 03-separation.tex:1065–1116,1211–1287.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open ChildFormula
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Equal selected tests and lifts identify the whole scalar isolation
formula, while keeping all independent jets in its formula evaluation. -/
theorem probe_selected_scalar_evaluation {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (T' : PacketTest F n b R')
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    (request : R' = R) (test : HEq T' T) (lifts : E'.lift = E.lift)
    (p : Fin m) (hp : p.val + 1 < m) (ell : Space m) (a : ℝ)
    (prefixLabel : ∀ sign, (sign, ⟨p.castSucc, prefixCoefficients ell p⟩) ∈ R.labels)
    (child : ∀ sign, (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈ R.labels) :
    ∃ (start : ℝ) (evaluation : ∀ sign, FormulaEvaluation E' (childIsolationFormula C sign p ell a)
      {z ∈ (T'.geometry.room sign p).collar | start ≤ z.re}),
      ∀ sign z, z ∈ (T'.geometry.room sign p).collar → start ≤ z.re →
        (evaluation sign).jet [] z =
          Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
            (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  subst R'
  cases eq_of_heq test
  obtain ⟨start, hstart⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (T.workingAnchor - R.backstep)).and
      (E.coverage_ready.and E'.coverage_ready))
  let Ω := fun sign => {z ∈ (T.geometry.room sign p).collar | start ≤ z.re}
  have hprefix sign {z : ℂ} (hz : z ∈ (T.geometry.room sign p).collar) :
      z ∈ (T.geometry.room sign p).belowSide :=
    BandRoom.fringe_subset_belowSide _ (probe_collar_subset_fringe T.geometry sign p hz)
  have hnext sign {z : ℂ} (hz : z ∈ (T.geometry.room sign p).collar) :
      z ∈ (T.geometry.room sign ⟨p.val + 1, hp⟩).belowSide :=
    probe_fringe_next_usable sign p hp z (probe_collar_subset_fringe T.geometry sign p hz)
  have domainPrefix sign : Ω sign ⊆ E'.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ :=
    fun z hz => E'.requested_band sign p _ (prefixLabel sign)
      ⟨hprefix sign hz.1, (hstart _ hz.2).1, (hstart _ hz.2).2.2⟩
  have domainChild sign : Ω sign ⊆ E'.domain sign (PacketLabel.child p (prefixCoefficients ell p) a) :=
    fun z hz => E'.requested_band sign ⟨p.val + 1, hp⟩ _ (child sign)
      ⟨hnext sign hz.1, (hstart _ hz.2).1, (hstart _ hz.2).2.2⟩
  let evaluation := fun sign => childIsolationFormulaEvaluation E' sign p ell a
    (D := Ω sign) (fun _ hz => hz.1.1) (domainPrefix sign) (domainChild sign)
  refine ⟨start, evaluation, ?_⟩
  intro sign z hz hw
  obtain ⟨hu, hr, hr'⟩ := hstart _ hw
  have rawEq (j : Fin m) (α : Space j.val)
      (hlabel : (sign, ⟨j.castSucc, α⟩) ∈ R.labels)
      (hroom : z ∈ (T.geometry.room sign j).belowSide) :
      (E'.raw sign ⟨j.castSucc, α⟩).jet [] z = (E.raw sign ⟨j.castSucc, α⟩).jet [] z := by
    apply probe_lifted_empty_jet_eq _ _ _ z
      (E'.requested_band sign j α hlabel ⟨hroom, hu, hr'⟩) (E.requested_band sign j α hlabel ⟨hroom, hu, hr⟩) rfl
    rw [E'.raw_lift, E.raw_lift, lifts]
  rw [Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.childIsolation_empty_geometric_on
    sign p ell a (evaluation sign) ⟨hz, hw⟩ hz]
  rw [rawEq p _ (prefixLabel sign) (hprefix sign hz),
    Hilbert16.Blueprint.child_label_next_prefix p ell a hp]
  congr 1
  exact rawEq ⟨p.val + 1, hp⟩ _
    (by rw [← Hilbert16.Blueprint.child_label_next_prefix p ell a hp]; exact child sign)
    (hnext sign hz)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
