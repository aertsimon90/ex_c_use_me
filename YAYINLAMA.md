# PyPI'ye yayınlama (tüm işletim sistemleri)

1. Projeyi bir GitHub deposuna yükle (gizli `.github` klasörü dahil).
2. PyPI > Account > Publishing bölümünde "pending publisher" ekle:
   proje adı `ex_c_use_me`, GitHub sahibi ve depo adın, workflow `release.yml`.
3. `git tag v1.0.0 && git push origin v1.0.0`

GitHub Actions; Linux (x86_64, ARM), Windows (x64, x86, ARM) ve macOS
(Intel, Apple Silicon) için wheel'leri derler, test eder ve yayınlar.
Kullanıcıların derleyiciye ihtiyacı olmaz.
