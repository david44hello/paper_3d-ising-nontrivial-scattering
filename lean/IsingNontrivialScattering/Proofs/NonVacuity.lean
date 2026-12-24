-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.NonVacuityA
import IsingNontrivialScattering.Proofs.NonVacuityB

@[expose] public section

namespace IsingNontrivialScattering.Proofs

/-- Inhabitation of all five base paper interface structures, wiring
`SourceDecaySystem → FourCurrentSystem → FixedDiskSystem → LSZDoubleSystem` consistently. -/
theorem interfaces_nonvacuous :
    Nonempty OddSpectrumSystem ∧
    Nonempty SourceDecaySystem ∧
    Nonempty FourCurrentSystem ∧
    Nonempty FixedDiskSystem ∧
    Nonempty LSZDoubleSystem := by
  obtain ⟨hsrc, fc, hfc_m, hfc_M, hfc_Uj_diam, hfc_intJ, hfc_Uj_int⟩ := nonvacuity_parts_A
  obtain ⟨hodd, hfix, hlszd⟩ :=
    nonvacuity_parts_B fc hfc_m hfc_M hfc_Uj_diam hfc_intJ hfc_Uj_int
  exact ⟨hodd, hsrc, ⟨fc⟩, hfix, hlszd⟩

end IsingNontrivialScattering.Proofs
