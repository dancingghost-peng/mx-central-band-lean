# Third-party source notice

Six Lean files contain adaptations of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5), by its contributors, at revision `55270df807213fc3584523d09e0311d7dc073ff5`. The upstream [Apache License, Version 2.0](PrimeNumberTheoremAnd.LICENSE) is included. Each file keeps its source URL and a description of the changes. The adaptations rename imports and omit blueprint annotations and unrelated sections.

| Local module | Source under the upstream `PrimeNumberTheoremAnd/` directory |
|---|---|
| [PntLib45Asymptotics](../src/PntLib45Asymptotics.lean) | `Mathlib/Analysis/Asymptotics/Asymptotics.lean` |
| [PntLib45Fourier](../src/PntLib45Fourier.lean) | `Fourier.lean` |
| [PntLib45SmoothExistence](../src/PntLib45SmoothExistence.lean) | `SmoothExistence.lean` |
| [PntLib45Sobolev](../src/PntLib45Sobolev.lean) | `Sobolev.lean` |
| [PntLib45Support](../src/PntLib45Support.lean) | `Mathlib/Algebra/Notation/Support.lean` |
| [PntLib45Wiener](../src/PntLib45Wiener.lean) | `Wiener.lean` |

Lake obtains the dependencies in [the lockfile](../lake-manifest.json) from their upstream repositories. This notice concerns the adapted files only. No license for the remaining original project sources is granted by this notice.
