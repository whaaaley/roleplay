package files

import (
	"io/fs"
	"os"
	"path/filepath"
)

func readFile(path string) ([]byte, error) { return os.ReadFile(path) }

func writeFile(path string, held []byte) error {
	return os.WriteFile(path, held, 0o644) //nolint:gosec // Whoever runs the app reads it.
}

// filesIn gives each file below this path, or the path itself when it is a file.
func filesIn(path string) ([]string, error) {
	var files []string
	err := filepath.WalkDir(path, func(at string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !entry.IsDir() {
			files = append(files, at)
		}
		return nil
	})
	return files, err
}

// sameFile says whether two paths lead to one file. It is known only when both are there.
func sameFile(one, other string) (same, known bool) {
	first, err := os.Stat(one)
	if err != nil {
		return false, false
	}
	second, err := os.Stat(other)
	if err != nil {
		return false, false
	}
	return os.SameFile(first, second), true
}

func linkOf(path string) (string, error) { return os.Readlink(path) }

func realOf(folder string) (string, error) { return filepath.EvalSymlinks(folder) }

func wholeOf(folder string) (string, error) { return filepath.Abs(folder) }
