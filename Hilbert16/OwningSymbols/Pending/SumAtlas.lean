import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The sum atlas

Source: 04-calculus.tex:245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Tree `addPacketTrees V₁.tree V₂.tree` (children unions, array sum); raws
`liftedAdd (V₁.raw sign α) (V₂.raw sign α)` at every label; central `liftedAdd V₁.central
V₂.central`; coefficients: the sums of the summand ordinary coefficients (domain intersection;
the tree coefficient of the sum array is the sum of coefficients). `raw_independent`: both summands
are independent before the level. `root_coverage`/`root_identity`: from the summands' (an `AddRep`
of the root gives the two root representatives, hence two central ones at the same lift).
`terminal_identity`: sum of the summands'. `absent_raw`: a child outside the union is outside both
child sets, so both summand raws vanish. -/

/-- Terminal germs of a sum tree are the sums of the terminal germs. -/
private theorem sumTree_coeff (T1 T2 : PacketTree m n b) (sign : Bool) (ν : Space m) :
    ((addPacketTrees T1 T2).array sign).coeff (exponentOfCoordinates m ν) =
      (T1.array sign).coeff (exponentOfCoordinates m ν) +
        (T2.array sign).coeff (exponentOfCoordinates m ν) := by
  rw [addPacketTrees, Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply]

/-- The atlas of a sum: union children, summed raw functions and summed terminal germs. -/
private def sumAtlasOf (V₁ V₂ : PacketAtlas Tag F n b) : PacketAtlas Tag F n b where
  tree := addPacketTrees V₁.tree V₂.tree
  raw := fun sign α => liftedAdd (V₁.raw sign α) (V₂.raw sign α)
  raw_independent := fun sign α =>
    liftedAdd_independent (V₁.raw_independent sign α) (V₂.raw_independent sign α)
  central := liftedAdd V₁.central V₂.central
  central_holomorphic := fun r =>
    ((V₁.central_holomorphic r.repF).mono Set.inter_subset_left).add
      ((V₂.central_holomorphic r.repG).mono Set.inter_subset_right)
  root_coverage := by
    intro sign r x hx
    have hxmem : x ∈ (V₁.raw sign (PacketLabel.root m)).domain r.repF ∧
        x ∈ (V₂.raw sign (PacketLabel.root m)).domain r.repG := hx
    obtain ⟨s1⟩ := V₁.root_coverage sign r.repF x hxmem.1
    obtain ⟨s2⟩ := V₂.root_coverage sign r.repG x hxmem.2
    exact ⟨{
      representative := {
        lift := r.lift
        repF := s1.representative
        repG := s2.representative
        coherentF := s1.same_lift.trans r.coherentF
        coherentG := s2.same_lift.trans r.coherentG }
      contains := ⟨s1.contains, s2.contains⟩
      same_lift := rfl }⟩
  root_identity := by
    intro sign lift x r s
    have hFtag : (V₁.raw sign (PacketLabel.root m)).tag r.representative.repF = lift :=
      r.representative.coherentF.trans r.same_lift
    have hGtag : (V₂.raw sign (PacketLabel.root m)).tag r.representative.repG = lift :=
      r.representative.coherentG.trans r.same_lift
    have hFcent : V₁.central.tag s.representative.repF = lift :=
      s.representative.coherentF.trans s.same_lift
    have hGcent : V₂.central.tag s.representative.repG = lift :=
      s.representative.coherentG.trans s.same_lift
    have h1 := V₁.root_identity sign lift x
      ⟨r.representative.repF, r.contains.1, hFtag⟩
      ⟨s.representative.repF, s.contains.1, hFcent⟩
    have h2 := V₂.root_identity sign lift x
      ⟨r.representative.repG, r.contains.2, hGtag⟩
      ⟨s.representative.repG, s.contains.2, hGcent⟩
    unfold RepresentativeAt.value at h1 h2
    change (V₁.raw sign (PacketLabel.root m)).value r.representative.repF x +
        (V₂.raw sign (PacketLabel.root m)).value r.representative.repG x =
      V₁.central.value s.representative.repF x +
        V₂.central.value s.representative.repG x
    rw [h1, h2]
  coefficient := fun sign ν =>
    ordinaryCoefficientRewrite (sumTree_coeff V₁.tree V₂.tree sign ν).symm
      (ordinaryCoefficientAdd (V₁.coefficient sign ν) (V₂.coefficient sign ν))
  terminal_identity := by
    intro sign ν r x hx hord
    have hxmem : x ∈ (V₁.raw sign (PacketLabel.leaf m ν)).domain r.repF ∧
        x ∈ (V₂.raw sign (PacketLabel.leaf m ν)).domain r.repG := hx
    have hordmem :
        (fun j => x (Fin.castAdd k j)) ∈ (V₁.coefficient sign ν).domain ∧
        (fun j => x (Fin.castAdd k j)) ∈ (V₂.coefficient sign ν).domain := hord
    have h1 := V₁.terminal_identity sign ν r.repF x hxmem.1 hordmem.1
    have h2 := V₂.terminal_identity sign ν r.repG x hxmem.2 hordmem.2
    change (V₁.raw sign (PacketLabel.leaf m ν)).value r.repF x +
        (V₂.raw sign (PacketLabel.leaf m ν)).value r.repG x =
      (V₁.coefficient sign ν).value (fun j => x (Fin.castAdd k j)) +
        (V₂.coefficient sign ν).value (fun j => x (Fin.castAdd k j))
    rw [h1, h2]
  absent_raw := by
    intro sign j α a hmiss r x hx
    simp only [addPacketTrees, unionTreeChildren, Set.mem_union] at hmiss
    have h1 : a ∉ V₁.tree.children sign j α := fun h => hmiss (Or.inl h)
    have h2 : a ∉ V₂.tree.children sign j α := fun h => hmiss (Or.inr h)
    have hxmem : x ∈ (V₁.raw sign (PacketLabel.child j α a)).domain r.repF ∧
        x ∈ (V₂.raw sign (PacketLabel.child j α a)).domain r.repG := hx
    have z1 := V₁.absent_raw sign j α a h1 r.repF x hxmem.1
    have z2 := V₂.absent_raw sign j α a h2 r.repG x hxmem.2
    change (V₁.raw sign (PacketLabel.child j α a)).value r.repF x +
        (V₂.raw sign (PacketLabel.child j α a)).value r.repG x = 0
    rw [z1, z2, add_zero]

/-- The sum of two atlases. Source: 04-calculus.tex:245–268. -/
theorem sumAtlas_exists (V₁ V₂ : PacketAtlas Tag F n b) :
    ∃ V : PacketAtlas Tag F n b, V.tree = addPacketTrees V₁.tree V₂.tree ∧
      ∀ sign α, V.raw sign α = liftedAdd (V₁.raw sign α) (V₂.raw sign α) :=
  ⟨sumAtlasOf V₁ V₂, rfl, fun _ _ => rfl⟩

end Hilbert16.OwningSymbols
