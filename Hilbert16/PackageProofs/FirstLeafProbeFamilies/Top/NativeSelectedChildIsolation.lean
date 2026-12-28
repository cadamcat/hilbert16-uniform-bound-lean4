import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildEarlierFold
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeChildIsolationFromEarlier
import Hilbert16.Retest.PrefixSupport
/-!
# Retaining every selected child transition

Finite earlier-child induction and the actual scalar construction supply
both the next controlled family and its full child-isolation records.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The selected coordinate has a fully controlled successor after
all its actual earlier children have been constructed and upgraded. -/
theorem probe_native_selected_child_isolation
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R.labels)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (Gnew : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩
        (exponentCoordinates m ν))
      (Qnew : CoupledQuantitativeControl Gnew) (Pnew : SelectedCoupledFamily D.pathSupply Gnew),
      0 ≤ shift ∧ (probeChildRequest C (exponentCoordinates m ν) R p (exponentCoordinates m ν p) ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (probeChildRequest C (exponentCoordinates m ν) R p (exponentCoordinates m ν p) ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      (∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R'.ordinary.larger ⊆ U) ∧
      Gnew.bounds.constant = S'.bounds.constant ∧ Qnew.far.threshold = Gnew.bounds.threshold ∧
      (∀ q, (Pnew.selected q).history = S'.history q ∧
        (Pnew.selected q).control.far.threshold = Qnew.far.threshold ∧
        (Pnew.selected q).coupled.bounds.threshold = Gnew.bounds.threshold) ∧
      Qnew.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (P.selected q) (exponentCoordinates m ν p))
        (Ki ci : ℝ), 0 < Ki ∧ 0 < ci ∧ ∀ q,
        ∃ I : ChildIsolation (P.selected q) (exponentCoordinates m ν p) (earlier q) hp,
          HEq I.next (Pnew.selected q) ∧ I.constant = Ki ∧ I.precision = ci := by
  classical
  let a := exponentCoordinates m ν p
  let hfin := earlierChildSet_finite C p (exponentCoordinates m ν) a
  let paid : Finset ℝ := hfin.toFinset
  have earlier := probe_native_child_all_earlier ν first p hp positive S certified Q P
    exact₀ history₀ control₀ joins items announced clock offset anchor
  have each (t : {t : ℝ // t ∈ paid}) := earlier t.val (hfin.mem_toFinset.mp t.property)
  choose Rold Sold Hold Zold Kold cold certold hKold hcold data using each
  have full :=
    probe_native_child_isolation_from_earlier ν p hp positive a S certified Q P (Or.inl rfl)
      joins items announced clock offset anchor paid
      (fun t ht => (hfin.mem_toFinset.mp ht).2)
      (fun t ht => hfin.mem_toFinset.mpr ht) Rold Sold Hold Zold Kold cold
      (fun t q => ⟨(data t q).1, (data t q).2.1, (data t q).2.2.1, (data t q).2.2.2.1⟩)
      (fun t q => (data t q).2.2.2.2.2.2)
  dsimp only [a] at full
  obtain ⟨ε, hε, R₁, shift, S₁, G₁, Q₁, P₁, hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, gap, hconstant, hfar, hP, hloss, Ki, ci, hKi, hci, records⟩ := full
  let previous : ∀ q, EarlierChildrenUpgraded (P.selected q) (exponentCoordinates m ν p) :=
    fun q t ht => Zold ⟨t, hfin.mem_toFinset.mpr ht⟩ q
  let payload (ell' : Space m) : Prop :=
    ∃ (G₂ : CoupledFamily S₁.family S₁.evaluation ⟨p.val + 1, hp⟩ ell')
      (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂),
      G₂.bounds.constant = S₁.bounds.constant ∧ Q₂.far.threshold = G₂.bounds.threshold ∧
      (∀ q, (P₂.selected q).history = S₁.history q ∧
        (P₂.selected q).control.far.threshold = Q₂.far.threshold ∧
        (P₂.selected q).coupled.bounds.threshold = G₂.bounds.threshold) ∧
      Q₂.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∀ q, ∃ I : ChildIsolation (P.selected q) (exponentCoordinates m ν p) (previous q) hp,
        HEq I.next (P₂.selected q) ∧ I.constant = Ki ∧ I.precision = ci
  have packed : payload (Function.update (exponentCoordinates m ν) p (exponentCoordinates m ν p)) :=
    ⟨G₁, Q₁, P₁, hconstant, hfar, hP, hloss, records⟩
  have hupdate : Function.update (exponentCoordinates m ν) p (exponentCoordinates m ν p) =
      exponentCoordinates m ν := by
    funext j
    by_cases h : j = p
    · subst j; exact Function.update_self _ _ _
    · exact Function.update_of_ne h _ _
  have canonical : payload (exponentCoordinates m ν) := (congrArg payload hupdate).mp packed
  obtain ⟨G₂, Q₂, P₂, hconstant₂, hfar₂, hP₂, hloss₂, records₂⟩ := canonical
  exact ⟨ε, hε, R₁, shift, S₁, G₂, Q₂, P₂, hshift, href, hext, hjoins,
    hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
    hitems, hconstant₂, hfar₂, hP₂, hloss₂, previous, Ki, ci, hKi, hci, records₂⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
