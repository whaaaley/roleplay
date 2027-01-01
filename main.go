package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/signal"
	"strings"

	"github.com/whaaaley/roleplay/src/files"
	"github.com/whaaaley/roleplay/src/repl"
)

const usage = `roleplay                       opens a REPL
roleplay test <files, folders>  checks programs and runs their tests. A file is one program, and so is a folder
roleplay build <file, folder> <to> [<tests>]  checks a program and writes it to a file for the engine, and its tests about every case to another for Lean`

func main() {
	err := run(os.Args[1:])
	if err == nil {
		return
	}
	if !errors.Is(err, files.ErrFailed) {
		fmt.Fprintln(os.Stderr, err)
	}
	os.Exit(1)
}

func run(args []string) error {
	if len(args) == 0 {
		return repl.Main()
	}
	if args[0] == "build" && (len(args) == 3 || len(args) == 4) {
		return files.Build(os.Stdout, args[1], args[2], strings.Join(args[3:], ""))
	}
	if args[0] != "test" || len(args) == 1 {
		return errors.New(usage)
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	return files.Test(ctx, os.Stdout, args[1:])
}
