import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.TerminalCauchyWindowsExist
import Hilbert16.Separation.Pending.TerminalInnerLimit
import Hilbert16.Separation.Pending.TerminalRealLimit
/-!
The terminal comparison on finite windows: Cauchy windows from the inner-wedge geometry,
the common source envelope and the last logarithm; window limits from the logarithmic
maximum principle with lateral angles and end barriers.
Source: 03-separation.tex:1128–1209,1335–1374,1410–1427.
-/

open Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- Terminal Cauchy windows for every controlled terminal family.
Source: 03-separation.tex:1128–1147,1168–1197,1335–1374,1410–1427. -/
theorem separation_terminal_cauchy_windows_proof
    (A : ControlledTerminalFamily V p ell a last) : Nonempty (TerminalCauchyWindows A) :=
  exists_terminalCauchyWindows A

/-- Both real-ray limits from the two lateral sides, then the inner limit from their equality.
Source: 03-separation.tex:1148–1209,1410–1427. -/
theorem separation_terminal_window_limits_proof
    (A : ControlledTerminalFamily V p ell a last) (B : TerminalCauchyWindows A)
    (t : Space n) (window : TerminalOrdinaryWindow A t) : TerminalWindowLimits A t :=
  ⟨fun sign => terminal_real_limit A B t window sign,
    terminal_inner_limit A B t window
      (tendsto_nhds_unique (terminal_real_limit A B t window true)
        (terminal_real_limit A B t window false))⟩

end Hilbert16.Blueprint.Packages
